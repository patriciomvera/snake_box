import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s24263 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 123156242235488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515697) (lf 7527046284777389129752) (lf 1515697) (lf 1515697)) (node (lf 15638012101) (lf 1062963871671484496) (lf 15638012101) (lf 15638012101)) (lf 1135037413527748780)) (node (node (lf 900803498022584452) (lf 1134993975838007326) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 106114751783057) (lf 7084333437505344225310) (lf 106114751783057) (lf 106114751783057)) (node (lf 123159329702032) (lf 1153051256509267982) (lf 123159329702032) (lf 123159329702032)) (lf 1007723)) (node (node (lf 1220629) (lf 1008916274136809539) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 9298077843139431333934) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 7305739405685070168100) (lf 1810635) (lf 1810635)) (lf 3260711)) (node (node (lf 1269899) (lf 918829991159496750) (lf 1269899) (lf 1269899)) (node (lf 1564831) (lf 738675560569667598) (lf 1564831) (lf 1564831)) (node (lf 7047258181) (lf 8560181064089500958776) (lf 7047258181) (lf 7047258181)) (lf 3211609))) (node (node (node (lf 1089541) (lf 878301993096364056) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 7084360455804573614104) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 7231862344203410636812) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1657385143260479536)) (node (node (lf 112709673787531) (lf 1135001675037114412) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864371) (lf 8265006123018195828766) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 8707691946493453205524) (lf 134704470204565) (lf 134704470204565)) (lf 17249001663)) (node (node (lf 7822230218758660702340) (lf 1008922871206674499) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 8265006136212335362102) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1153030367264423972) (lf 8389369933) (lf 8389369933)) (lf 3391797)) (node (node (lf 6509813785) (lf 918834389206007862) (lf 6509813785) (lf 6509813785)) (node (lf 614467) (lf 1062934734143586324) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 8560181070686570725444) (lf 15369543845) (lf 15369543845)) (lf 3506545))) (node (node (node (lf 13221798021) (lf 1008889885857701912) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 864774696573861912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 9002902897670079692812) (lf 130305886822541) (lf 130305886822541)) (lf 139104664576181)) (node (node (lf 9961593105864873598982) (lf 918833290969448500) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 6936804533563976614036) (lf 9298167906335885885470) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 7231862349700968775702) (lf 135804116164759) (lf 135804116164759)) (lf 3293443)) (node (node (lf 100615985504407) (lf 900803498022076440) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575917) (lf 8265105220901695832128) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 7674674288259443916838) (lf 1843423) (lf 1843423)) (lf 3408193)) (node (node (lf 10773348927598900822020) (lf 1135017066924834888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7822338331541218279556) (lf 1098968479434702884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 8781587036667273412678) (lf 16577781927) (lf 16577781927)) (lf 83572547674136))) (node (node (node (lf 13356032135) (lf 864777994370547742) (lf 13356032135) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 963853888912998424) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 8560027918612425900046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577781975)) (node (node (lf 11879456911) (lf 105558351306816) (lf 11879456911) (lf 11879456911)) (node (lf 135801968418967) (lf 1008900880974069804) (lf 135801968418967) (lf 135801968418967)) (node (lf 794709) (lf 7674593222366639472676) (lf 794709) (lf 794709)) (lf 3473693)) (node (node (lf 1677910037) (lf 963857191340261406) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 129752774959212) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 8707755012281399296048) (lf 1892581) (lf 1892581)) (lf 3375437)) (node (node (lf 11745419399) (lf 6346391613663047041048) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 1107982275759226928) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389501005) (lf 1153052360450097232) (lf 8389501005) (lf 8389501005)) (lf 105562780491840)))) (node (node (node (node (lf 1335429) (lf 138548129792067) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1108013059937321064) (lf 5302231115) (lf 5302231115)) (lf 16040911023)) (node (node (lf 11476770955) (lf 819749701120606252) (lf 11476770955) (lf 11476770955)) (node (lf 12953460881) (lf 7084360459103108497438) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 7231862348601457147924) (lf 14295916691) (lf 14295916691)) (lf 14020088513050138345532)) (node (node (lf 46732801155093) (lf 112161125417036) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 1135002771931119662) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 8781478931584518651940) (lf 1826971) (lf 1826971)) (lf 3391789)) (node (node (lf 1302559) (lf 1008901983707070510) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 891797947900542990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 8560226100085774745656) (lf 7852564549) (lf 7852564549)) (lf 3440987))) (node (node (node (lf 2483200005) (lf 900809545872900120) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 7822230218754297856024) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 9002749775282748817420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577896691)) (node (node (lf 112711552835717) (lf 900827139535339566) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 8265042151815214858270) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 9002893894868871446548) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140753999085790)) (node (node (lf 17044108140563) (lf 1008923970718318659) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548467) (lf 8265096208204882935862) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 9002947946860493013028) (lf 15101305037) (lf 15101305037)) (lf 3408183)) (node (node (lf 6510092313) (lf 900825488254632000) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 792718756635082774) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 8560226106682844512324) (lf 7449927751) (lf 7449927751)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 1135014318682636312) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349415) (lf 9298023787849274884120) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 8781587004781436207116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134705544077493)) (node (node (lf 96216999387271) (lf 1008905283517022260) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 8264925065921484406828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 8781388851895389683734) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3482023)) (node (node (lf 100615985488019) (lf 963853892805378072) (lf 100615985488019) (lf 100615985488019)) (node (lf 499765) (lf 963880277192065096) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 9076861025044543668262) (lf 1826975) (lf 1826975)) (lf 3547567)) (node (node (lf 12148056197) (lf 1008918476381487180) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1044926383417786406) (lf 1630279) (lf 1630279)) (node (lf 860233) (lf 8707908146763358076998) (lf 860233) (lf 860233)) (lf 89620802043934))) (node (node (node (lf 13490135175) (lf 918823944785068062) (lf 13490135175) (lf 13490135175)) (node (lf 8781505959233624260750) (lf 8265096191712208519192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 9076536752677232869390) (lf 5436465229) (lf 5436465229)) (lf 7986913385)) (node (node (lf 14026940557) (lf 1008911880586788928) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 7896017207143898185774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794697) (lf 1153012775078117412) (lf 794697) (lf 794697)) (lf 3440927)) (node (node (lf 3825410071) (lf 810742500590780460) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 9002947953457562779696) (lf 1876131) (lf 1876131)) (lf 3359055)) (node (node (lf 127005875364007) (lf 7084261376612771282968) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 891820488761327684) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639757) (lf 9076897090125446414440) (lf 139104127639757) (lf 139104127639757)) (lf 112159850332195)))) (node (node (node (node (lf 1335431) (lf 878288798956634136) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 7379481339386699038744) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 6051171644292049518604) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449944145)) (node (node (lf 13624500363) (lf 900827139401121836) (lf 13624500363) (lf 13624500363)) (node (lf 12282405043) (lf 9297969747952281223198) (lf 12282405043) (lf 12282405043)) (node (lf 5704933445) (lf 8707601874500905631764) (lf 5704933445) (lf 5704933445)) (lf 141304224653533)) (node (node (lf 117108257235091) (lf 954875284275494988) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 7084369478396991160372) (lf 12416639129) (lf 12416639129)) (node (lf 999920077649821850) (lf 7674728330355460833316) (lf 999920077649821850) (lf 999920077649821850)) (lf 3359023)) (node (node (lf 122606218043535) (lf 918833289694380084) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197695665) (lf 1071941932995690510) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443580645) (lf 9003056044246666379320) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 1220741) (lf 89620398850072) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 7084369463003828371480) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 6789194529629104635916) (lf 130305886871749) (lf 130305886871749)) (lf 16577880243)) (node (node (lf 918828891648401546) (lf 95668451000366) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93091568025198314593337380) (lf 9298077834343338311710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151175) (lf 1153035863748902932) (lf 5839151175) (lf 5839151175)) (lf 17249050849)) (node (node (lf 47832446984211) (lf 1135030259721961539) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564843) (lf 7896107289032050409536) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 8781695104366632828964) (lf 16980353229) (lf 16980353229)) (lf 3211577)) (node (node (lf 1351843) (lf 963875883037933632) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 1107970730551590934) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 1153035866970128452) (lf 6912794663) (lf 6912794663)) (lf 3391869))) (node (node (node (lf 1237127) (lf 783715955963707422) (lf 1237127) (lf 1237127)) (node (lf 61026049810471) (lf 7896107267041817853976) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139599) (lf 6051198666989325418510) (lf 44535523139599) (lf 44535523139599)) (lf 1103514964915290292)) (node (node (lf 6420178585566483398790) (lf 864791194952532022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 8264952087519248678956) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167561) (lf 8560181045397803286550) (lf 5839167561) (lf 5839167561)) (lf 3178765)) (node (node (lf 118209782210711) (lf 783713206245113886) (lf 118209782210711) (lf 118209782210711)) (node (lf 1024061) (lf 9298167929425630068808) (lf 1024061) (lf 1024061)) (node (lf 141302345474257) (lf 9002839867066505691184) (lf 141302345474257) (lf 141302345474257)) (lf 3293509)) (node (node (lf 8412526040113556504708) (lf 123154966773838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 828759098861748272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 9076861042636729712710) (lf 16040960235) (lf 16040960235)) (lf 94567664214060))) (node (node (node (lf 13490069637) (lf 86866653634590) (lf 13490069637) (lf 13490069637)) (node (lf 4362477615) (lf 9298167903037351002136) (lf 4362477615) (lf 4362477615)) (node (lf 6510223437) (lf 1153018271159943182) (lf 6510223437) (lf 6510223437)) (lf 7986815033)) (node (node (lf 1543675923) (lf 1135012667535679552) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 7379562416274619760686) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 7674638258362913259556) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 466969) (lf 918828891647868972) (lf 466969) (lf 466969)) (node (lf 12953575599) (lf 891797947766325260) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 1153055656837546032) (lf 1892515) (lf 1892515)) (lf 3490127)) (node (node (lf 15637733541) (lf 7822131139562495524888) (lf 15637733541) (lf 15637733541)) (node (lf 7047028805) (lf 1071964473856475204) (lf 7047028805) (lf 7047028805)) (node (lf 139104127590573) (lf 1153055660864077932) (lf 139104127590573) (lf 139104127590573)) (lf 10939924558)))) (node (node (node (node (lf 1597579) (lf 783709902542848024) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 7895990173451506008088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 8707529812508821061644) (lf 44535388872717) (lf 44535388872717)) (lf 7315726385)) (node (node (lf 3020005381) (lf 107213927071788) (lf 3020005381) (lf 3020005381)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 9002803822876323872788) (lf 64327135043605) (lf 64327135043605)) (lf 1153060609204125884)) (node (node (lf 117110136283269) (lf 117653516173379) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 1008905279020580916) (lf 12953526425) (lf 12953526425)) (node (lf 794717) (lf 8707755005684329529380) (lf 794717) (lf 794717)) (lf 3506479)) (node (node (lf 999903581552459918) (lf 1008905282241953844) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231119024) (lf 882790749048438804) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676933) (lf 9076861034940148318264) (lf 15906676933) (lf 15906676933)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 954870333587488792) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 8264961083723387158552) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 1153018271025725452) (lf 114912724033677) (lf 114912724033677)) (lf 8389566517)) (node (node (lf 43433863667727) (lf 1135002771931029550) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 8265096195010743402526) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 1153055654958497812) (lf 65426780905495) (lf 65426780905495)) (lf 141304157438144)) (node (node (lf 84023517546408279848181766) (lf 783709907710230552) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1400987) (lf 8265060184905422045248) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 9003074047650059616292) (lf 6376054863) (lf 6376054863)) (lf 3473723)) (node (node (lf 1351717) (lf 109960827093064) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 891802896575283236) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 1153051260133146692) (lf 16577847527) (lf 16577847527)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 810734798842003486) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 7822338305145354944536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197523471) (lf 6789140487533087719438) (lf 61028197523471) (lf 61028197523471)) (lf 7986896951)) (node (node (lf 783713206245908614) (lf 918839888039215168) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104703966975552176150) (lf 7527172396562072010796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794711) (lf 9076861016248450646038) (lf 794711) (lf 794711)) (lf 3424531)) (node (node (lf 7896026202252887867526) (lf 900806796556959774) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 1008923970718318670) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 8560172052492199690288) (lf 140752589668560) (lf 140752589668560)) (lf 3227975)) (node (node (lf 10846928735012479320070) (lf 1135023663994601556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 1044931880975925296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943787) (lf 8781713142954398154832) (lf 16040943787) (lf 16040943787)) (lf 98966986424372))) (node (node (node (lf 1253521) (lf 1008895937332641822) (lf 1253521) (lf 1253521)) (node (lf 106114751783085) (lf 7895981169550786134046) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 8560226076996030562318) (lf 123709085556881) (lf 123709085556881)) (lf 860217)) (node (node (lf 14161191059) (lf 109956397858883) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 8265006131814288850990) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 9002803831672416895012) (lf 1007691) (lf 1007691)) (lf 3326245)) (node (node (lf 12416393365) (lf 1008900884195442732) (lf 12416393365) (lf 12416393365)) (node (lf 12819292319) (lf 1071941932861472780) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 8707746009480191049784) (lf 1990851) (lf 1990851)) (lf 3539285)) (node (node (lf 1450149) (lf 6420241640352802766872) (lf 1450149) (lf 1450149)) (node (lf 14027399367) (lf 1062958374113345606) (lf 14027399367) (lf 14027399367)) (lf 1135037413930598572) (lf 116561319952468))))) (node (node (node (node (node (lf 1106053) (lf 123154966773827) (lf 1106053) (lf 1106053)) (node (lf 1908913) (lf 774702704026288152) (lf 1908913) (lf 1908913)) (node (lf 15638077641) (lf 1071971070926241872) (lf 15638077641) (lf 15638077641)) (lf 1957999)) (node (node (lf 1138699) (lf 783720904101576748) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 783713201815928862) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 6125057704176870785044) (lf 1728595) (lf 1728595)) (lf 2072701)) (node (node (lf 3556941843) (lf 1008916280780783688) (lf 3556941843) (lf 3556941843)) (node (lf 3825639449) (lf 954858784151945262) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 7674674287159932289060) (lf 1810587) (lf 1810587)) (lf 3309863)) (node (node (lf 172045) (lf 95667175931950) (lf 172045) (lf 172045)) (node (lf 1581121) (lf 747682759824424974) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 8707755016679445807160) (lf 7047258149) (lf 7047258149)) (lf 3277145))) (node (node (node (lf 1409392645) (lf 864780748853870616) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 7379508360984463310872) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 7305649320498383061004) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657385143260282928)) (node (node (lf 95117487743109) (lf 1135014320024813612) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 9298023791147809767454) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 8781478922788425629716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17248936159)) (node (node (lf 954862087049461892) (lf 1008922877850550356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007659) (lf 900819986267308086) (lf 1007659) (lf 1007659)) (node (lf 761933) (lf 8560226089090658467876) (lf 761933) (lf 761933)) (lf 3424565)) (node (node (lf 532505) (lf 954863186225037366) (lf 532505) (lf 532505)) (node (lf 680003) (lf 1098963531162615828) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 9002902928456405270596) (lf 7449944167) (lf 7449944167)) (lf 3539313))) (node (node (node (lf 1543626759) (lf 1008913529116033048) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 7822284261949826400280) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 1153030365653811212) (lf 130306960629901) (lf 130306960629901)) (lf 139104664461525)) (node (node (lf 87420906365067) (lf 98966985883700) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 7527055302971760164908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 7305649325995941199894) (lf 135804116066455) (lf 135804116066455)) (lf 3350935)) (node (node (lf 118208171548823) (lf 918817896531591192) (lf 118208171548823) (lf 118208171548823)) (node (lf 532541) (lf 9298122889031309770816) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 1153022670817132582) (lf 15101321375) (lf 15101321375)) (lf 3440961)) (node (node (lf 12148121765) (lf 112159850348620) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 792724804284579878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 9002947965552190685254) (lf 15503777959) (lf 15503777959)) (lf 89620399390744))) (node (node (node (lf 1187975) (lf 878307491057238046) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1008889885857792024) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 8707601871202370748430) (lf 1712209) (lf 1712209)) (lf 16577781943)) (node (node (lf 14026940559) (lf 954868685058244672) (lf 14026940559) (lf 14026940559)) (node (lf 135801968320663) (lf 1135001672419491884) (lf 135801968320663) (lf 135801968320663)) (node (lf 696393) (lf 8560036937906308562980) (lf 696393) (lf 696393)) (lf 3490077)) (node (node (lf 1677910037) (lf 1008893187614048286) (lf 1677910037) (lf 1677910037)) (node (lf 4362592311) (lf 698136016963354636) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 8781541988576371720240) (lf 1925349) (lf 1925349)) (lf 3457357)) (node (node (lf 15503581351) (lf 6420178589958019465240) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 140749300785200) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 1153055658985029712) (lf 8389500973) (lf 8389500973)) (lf 107215269789760)))) (node (node (node (node (lf 1597573) (lf 138551552508028) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 9297933715856727310360) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 1071986464089030764) (lf 15772262603) (lf 15772262603)) (lf 131407344877742)) (node (node (lf 13624254603) (lf 864785697394393132) (lf 13624254603) (lf 13624254603)) (node (lf 864788446912544912) (lf 7379508364282998194206) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 7305649324896429572116) (lf 14430134419) (lf 14430134419)) (lf 114852565098911132447113276)) (node (node (lf 3556941829) (lf 112155421147203) (lf 3556941829) (lf 3556941829)) (node (lf 101717107974297) (lf 9298113871936450363438) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 9076626836764408348708) (lf 1728715) (lf 1728715)) (lf 3457325)) (node (node (lf 2080563215) (lf 1135002773273673774) (lf 2080563215) (lf 2080563215)) (node (lf 106115557171377) (lf 936833944174329870) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564517) (lf 8707800052675719594040) (lf 7852564517) (lf 7852564517)) (lf 3473755))) (node (node (node (lf 4630683653) (lf 900827138058944536) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 7896017195049270280216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 1153011673955860492) (lf 114912724082885) (lf 114912724082885)) (lf 16443662547)) (node (node (lf 774698310208405636) (lf 918829992434565166) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 9298059819944828796958) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 9002902902068126203924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753998954686)) (node (node (lf 30238650343447) (lf 1008923977362178134) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 8265105215404137693238) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 9076734923155465437220) (lf 16980386013) (lf 16980386013)) (lf 3424567)) (node (node (lf 1297089473536049176) (lf 918839886764146752) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1728707) (lf 891797948437413910) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 8707800059272789360708) (lf 7449927719) (lf 7449927719)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 7527172385566955733016) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 9076861010750892507148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135041812513980628)) (node (node (lf 96217938927759) (lf 1008905279020490804) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 9297942734051098345516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 9076536757075279380502) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3514795)) (node (node (lf 118208171532435) (lf 1008889889079164952) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 1008916274136858696) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 7674674293757002055728) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 99517413499013) (lf 1135019265948090444) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 1062940781927301158) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 9076843028238220197958) (lf 15638257865) (lf 15638257865)) (lf 86871082819614))) (node (node (node (lf 1646727) (lf 918821190502998046) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 9298113859841822457880) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 1153011674090078222) (lf 5436465225) (lf 5436465225)) (lf 974965)) (node (node (lf 14027202705) (lf 1008911876090257472) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 8264952088618760306734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794649) (lf 6789194542823244169252) (lf 794649) (lf 794649)) (lf 3490079)) (node (node (lf 3825410069) (lf 819749699845537836) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 792718755963994124) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1153035865627951152) (lf 1925351) (lf 1925351)) (lf 3408207)) (node (node (lf 8486322024707295297670) (lf 7379409281792660979736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 936856485035114564) (lf 7047028807) (lf 7047028807)) (node (lf 139104127639725) (lf 1153055660595642472) (lf 139104127639725) (lf 139104127639725)) (lf 112161125957708)))) (node (node (node (node (lf 1597575) (lf 774708756306296856) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 7527055291976643887128) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9002650696090946486284) (lf 1679437) (lf 1679437)) (lf 7449944113)) (node (node (lf 7453250302387237781643) (lf 918828892922937388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 9002749779680795328532) (lf 46734814781461) (lf 46734814781461)) (lf 141304224653501)) (node (node (lf 117110136283283) (lf 1008918473160097859) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 8264961099116549947444) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 8560172045895129923620) (lf 1810525) (lf 1810525)) (lf 3408175)) (node (node (lf 855771350710796430) (lf 98965710815284) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 1098963530759962638) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 9076843020541638803512) (lf 15638241477) (lf 15638241477)) (lf 3514795))) (node (node (node (lf 1351813) (lf 83568118751256) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 7379517368183718068248) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 7305703363693911605260) (lf 112713566560397) (lf 112713566560397)) (lf 16309182643)) (node (node (lf 918828891447050372) (lf 107214061289518) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 954849988058923038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 9003074038853966594068) (lf 7986667591) (lf 7986667591)) (lf 17249050817)) (node (node (lf 47832447049751) (lf 1135030264486920288) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 8265042170506912530496) (lf 1564827) (lf 1564827)) (node (lf 1135030266232471756) (lf 9003056033251550101540) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3359035)) (node (node (lf 1368227) (lf 1008911879311720512) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 747687708499165220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1153049061109858372) (lf 16040927463) (lf 16040927463)) (lf 3416479))) (node (node (node (lf 1368199) (lf 783713201077731358) (lf 1368199) (lf 1368199)) (node (lf 61026049777679) (lf 8265042148516679974936) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 6051207674188580175886) (lf 61028331806791) (lf 61028331806791)) (lf 9298262528114529304756)) (node (node (lf 711647915559436422) (lf 1008906378532118582) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 712789) (lf 8560226081394077073430) (lf 712789) (lf 712789)) (lf 3244301)) (node (node (lf 6715326495144419672198) (lf 810734804009386014) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559221) (lf 1008918473160114252) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 1153022671488221232) (lf 123709958095056) (lf 123709958095056)) (lf 3342661)) (node (node (lf 1368103) (lf 138548129792078) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 882802294390292528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 1153051260267364422) (lf 15906726091) (lf 15906726091)) (lf 107213927612460))) (node (node (node (lf 1253509) (lf 954852741804097566) (lf 1253509) (lf 1253509)) (node (lf 4362477613) (lf 7084324430306089467934) (lf 4362477613) (lf 4362477613)) (node (lf 12396644407632502292552) (lf 1153022669206519822) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 974905)) (node (node (lf 10109185075051545919507) (lf 918844280247222339) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 35737953558581) (lf 864786791201767470) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 8560081973902582349860) (lf 761931) (lf 761931)) (lf 3227941)) (node (node (lf 10268893333) (lf 94567664304172) (lf 10268893333) (lf 10268893333)) (node (lf 12953575583) (lf 936833944040112140) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 7305793459875714990136) (lf 1990891) (lf 1990891)) (lf 3539279)) (node (node (lf 1450151) (lf 7895918115857467949080) (lf 1450151) (lf 1450151)) (node (lf 7047094345) (lf 1098986071620747332) (lf 7047094345) (lf 7047094345)) (lf 130307497500845) (lf 9664315459)))) (node (node (node (node (lf 1335443) (lf 810737553325326360) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8264925054926368129048) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9002677717688710758412) (lf 59928820162573) (lf 59928820162573)) (lf 7315529777)) (node (node (lf 5167751181) (lf 1008900885470511148) (lf 5167751181) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 864777995108745246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 1153018271562596372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153060608667254972)) (node (node (lf 810731505810817156) (lf 123151745400899) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864792845495992472) (lf 8265096207105371308084) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820749) (lf 8781541981979301953572) (lf 6241820749) (lf 6241820749)) (lf 3522863)) (node (node (lf 253977) (lf 1135006071808557108) (lf 253977) (lf 253977)) (node (lf 1153027620096901296) (lf 891797948303196180) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676901) (lf 1153051259327840312) (lf 15906676901) (lf 15906676901)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 963859940656201752) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 9297978751853001097240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 8707691942095406694412) (lf 130306960662733) (lf 130306960662733)) (lf 7852433461)) (node (node (lf 9961448981879698046982) (lf 819754099167117364) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 9298113863140357341214) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 6125057705276382412822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162371)) (node (node (lf 87421443301523) (lf 810731505474502680) (lf 87421443301523) (lf 87421443301523)) (node (lf 855787295240175770) (lf 1008911876090347584) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054815) (lf 9076861023945032040484) (lf 6376054815) (lf 6376054815)) (lf 3522875)) (node (node (lf 10773132750418740527108) (lf 954873081829687368) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 1044925283906158628) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 1153055658179723332) (lf 16040911047) (lf 16040911047)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 819744752982736926) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510351) (lf 7896125281440327368728) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 7231862345302922264590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7986667575)) (node (node (lf 783713206178758790) (lf 918839882200670272) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 7896107278036934131756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 712777) (lf 6494001601647080685604) (lf 712777) (lf 712777)) (lf 3277077)) (node (node (lf 7896026205551489900678) (lf 918821195066474526) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091061) (lf 1135030259721961550) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652176) (lf 1153029268558086192) (lf 140752589652176) (lf 140752589652176)) (lf 3260743)) (node (node (lf 10847144907794593103878) (lf 1008923973939626070) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 1062946279485440048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 9003074071839315427408) (lf 15772246187) (lf 15772246187)) (lf 107214464483380))) (node (node (node (lf 13490135185) (lf 1008893184392585246) (lf 13490135185) (lf 13490135185)) (node (lf 97318524526737) (lf 8264916051025648255006) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085524113) (lf 1153035863346249742) (lf 123709085524113) (lf 123709085524113)) (lf 1693418338862825528)) (node (node (lf 12013723795) (lf 109964249645128) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 900815588220796974) (lf 4362543159) (lf 4362543159)) (node (lf 12765696389844770111562) (lf 9076590807967389319204) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3162407)) (node (node (lf 101165338640532) (lf 1135001673762045996) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564855) (lf 1098963530625744908) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 9002893914660080746552) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 1515685) (lf 6641602569237720039448) (lf 1515685) (lf 1515685)) (node (lf 15638012103) (lf 1071965573368102982) (lf 15638012103) (lf 15638012103)) (lf 1067481769849749676) (lf 117658684096598))))) (node (node (node (node (node (lf 1138821) (lf 123158389719136) (lf 1138821) (lf 1138821)) (node (lf 1908921) (lf 7822194189957278826520) (lf 1908921) (lf 1908921)) (node (lf 1044949476249747652) (lf 1062977065811017832) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449731119)) (node (node (lf 1006739467) (lf 878297596391964716) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 7822203200455068467230) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 6493992585651732906004) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675347516)) (node (node (lf 3556974613) (lf 1135017065582231619) (lf 3556974613) (lf 3556974613)) (node (lf 4362543129) (lf 963865983540903982) (lf 4362543129) (lf 4362543129)) (node (lf 1827027) (lf 8560118002699601379364) (lf 1827027) (lf 1827027)) (lf 3326247)) (node (node (lf 761877) (lf 954858788178526254) (lf 761877) (lf 761877)) (node (lf 4362592313) (lf 792718756098211854) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 9002902921859335503928) (lf 7315693637) (lf 7315693637)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 864774695835664408) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 7527082313574408159256) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 7674584201973245181964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657385142991847472)) (node (node (lf 112709673787525) (lf 864786796906020910) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 900806792127774750) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 9002839851673342902292) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248936127)) (node (node (lf 954862087250813060) (lf 1135023665269669972) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751533025017898) (lf 8265042165009354391606) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1024093) (lf 8707800041680603316260) (lf 1024093) (lf 1024093)) (lf 3522869)) (node (node (lf 794649) (lf 963870385479794742) (lf 794649) (lf 794649)) (node (lf 1614019) (lf 738675561106538518) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 9076689904751377694788) (lf 7047274567) (lf 7047274567)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 1134996726496591896) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 7896071238244798824472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 8560226075896518934540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664461493)) (node (node (lf 96216999387275) (lf 954862087988478004) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 783720898397323308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 7674584207470803320854) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3416479)) (node (node (lf 118207768879239) (lf 83572548026392) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389140541) (lf 9298167925027583557696) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 8707800042780114944038) (lf 1827031) (lf 1827031)) (lf 3473729)) (node (node (lf 11611185285) (lf 954875280852942924) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 882796796832153638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 9076734941847163109446) (lf 1908841) (lf 1908841)) (lf 83572547936280))) (node (node (node (lf 13490069639) (lf 900809546275553310) (lf 13490069639) (lf 13490069639)) (node (lf 8781505959783715651726) (lf 1134990677303214104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523156041) (lf 8781388847497343172622) (lf 44535523156041) (lf 44535523156041)) (lf 16577650871)) (node (node (lf 114910844559503) (lf 954868679756505152) (lf 114910844559503) (lf 114910844559503)) (node (lf 7010591510958326464662) (lf 9298167914032467279916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704851481) (lf 8781397866791225835556) (lf 5704851481) (lf 5704851481)) (lf 3359007)) (node (node (lf 3825410071) (lf 1134993977180651550) (lf 3825410071) (lf 3825410071)) (node (lf 4362592303) (lf 698139315498287116) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 8560226095687728234544) (lf 1990885) (lf 1990885)) (lf 3490125)) (node (node (lf 15503646887) (lf 6641539518842936737816) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 882806692436803640) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 9003074085033454960744) (lf 7315497005) (lf 7315497005)) (lf 109962102702152)))) (node (node (node (node (lf 1138823) (lf 734173610880778264) (lf 1138823) (lf 1138823)) (node (lf 3154468875) (lf 6641611576436974796824) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 1108015261108060268) (lf 13758980235) (lf 13758980235)) (lf 7449976937)) (node (node (lf 11476787339) (lf 878307491996762156) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 7822230222052832739358) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 7674584206371291693076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224719085)) (node (node (lf 5704687637) (lf 112163272900684) (lf 5704687637) (lf 5704687637)) (node (lf 12953526455) (lf 8265105211006091182126) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 1153022670682914852) (lf 1728667) (lf 1728667)) (lf 3506477)) (node (node (lf 10551960982613777367054) (lf 864790094165835828) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197728441) (lf 1044920335231418382) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 9002947957855609290808) (lf 6778560549) (lf 6778560549)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 918817891968114712) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 8264952076524132401176) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 9002758782482003574796) (lf 130306155323595) (lf 130306155323595)) (lf 16443662515)) (node (node (lf 918813498284261508) (lf 918829986596020270) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987297813) (lf 7822338308443889827870) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 8707800032884510294036) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140753462083774)) (node (node (lf 47830836387863) (lf 1135024762163740739) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 7527172407557188288576) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1153035864822644772) (lf 14832804045) (lf 14832804045)) (lf 3506487)) (node (node (lf 303139) (lf 105562780581952) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1062934734277804054) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 8781587035567761784900) (lf 7986798663) (lf 7986798663)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 774706001822973982) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 900803493592891416) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 1153051256375050252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135041812513980596)) (node (node (lf 96217938911371) (lf 1008913530995081268) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1153011674626949142) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3547567)) (node (node (lf 100615985488007) (lf 1134990678645768216) (lf 100615985488007) (lf 100615985488007)) (node (lf 499757) (lf 8265096218100487585864) (lf 499757) (lf 499757)) (node (lf 794705) (lf 8707691961886615994416) (lf 794705) (lf 794705)) (lf 3195205)) (node (node (lf 125906229502117) (lf 116557896908878) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 1071947981182058534) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638241481) (lf 1153049061244076102) (lf 15638241481) (lf 15638241481)) (lf 107212988088350))) (node (node (node (lf 10268844165) (lf 918841536971112478) (lf 10268844165) (lf 10268844165)) (node (lf 35737416622125) (lf 8265105198911463276568) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 7231916388498450808846) (lf 6510223439) (lf 6510223439)) (lf 7986913337)) (node (node (lf 936845489248256140) (lf 1008913531800387648) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076653869361651826838) (lf 7379517380278345973806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 598041) (lf 7231916400593078714404) (lf 598041) (lf 598041)) (lf 3211553)) (node (node (lf 204821) (lf 864785696119324716) (lf 204821) (lf 204821)) (node (lf 4228243487) (lf 828747552983023628) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 9003074054247129382960) (lf 1990887) (lf 1990887)) (lf 3440975)) (node (node (lf 12416508069) (lf 7526983234382605828120) (lf 12416508069) (lf 12416508069)) (node (lf 5436416069) (lf 1044942876092203076) (lf 5436416069) (lf 5436416069)) (node (lf 130307900154029) (lf 9076870070726705397868) (lf 130307900154029) (lf 130307900154029)) (lf 112159850332227)))) (node (node (node (node (lf 1204363) (lf 878296495538143256) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 783709903281045528) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 1152999579327774732) (lf 42336231399437) (lf 42336231399437)) (lf 7449747505)) (node (node (lf 1155085) (lf 918841537910636588) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 7852433477) (lf 9002758786880050085908) (lf 7852433477) (lf 7852433477)) (lf 1153060609204256988)) (node (node (lf 117108257235077) (lf 1135019267223158860) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 8265006135112823734324) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 7674737337554715590692) (lf 6510321741) (lf 6510321741)) (lf 3440943)) (node (node (lf 999886538786652302) (lf 954862086713409588) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 738675560972320788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 8781713129760258621496) (lf 15638241445) (lf 15638241445)) (lf 3309923))) (node (node (node (lf 1613957) (lf 954852741401444376) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 7527091320773662916632) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 7674638245168773726220) (lf 130305886871693) (lf 130305886871693)) (lf 2007157)) (node (node (lf 918828891648401540) (lf 1008901980485607470) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025331) (lf 963857187447881758) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839052823) (lf 9076861015148939018260) (lf 5839052823) (lf 5839052823)) (lf 17248821441)) (node (node (lf 84023517438318590189256710) (lf 711652313672171544) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466539) (lf 9298059838636526469184) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 9076843009546522525732) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 1400995) (lf 1135012668878323776) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 792723704772952100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 9003074065242245660740) (lf 16577798375) (lf 16577798375)) (lf 3441021))) (node (node (node (lf 1630343) (lf 878297595452440606) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 9298059816646293913624) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 6125057700878335901710) (lf 44535523106831) (lf 44535523106831)) (lf 1135041811574325428)) (node (node (lf 783705509597364358) (lf 1008913531129298998) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93694038668630720082395158) (lf 7527136367765052981292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167513) (lf 8707800033984021921814) (lf 5839167513) (lf 5839167513)) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 819742003264143390) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 1135019264605536332) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 7305793455477668479024) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 30239724199943) (lf 963886878154211412) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023060679) (lf 891809493645049904) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 9076897071433748742214) (lf 15906726059) (lf 15906726059)) (lf 95668451541038))) (node (node (node (lf 13490135173) (lf 954849988058832926) (lf 13490135173) (lf 13490135173)) (node (lf 1369129474381430828) (lf 7527046288075924013086) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709085556937) (lf 7674737325460087685134) (lf 123709085556937) (lf 123709085556937)) (lf 958569)) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 7822284274044454305838) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007709) (lf 8707655926492527198244) (lf 1007709) (lf 1007709)) (lf 3260709)) (node (node (lf 101715094462613) (lf 954857688666898476) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581247) (lf 1044920335097200652) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 7674728341350577111096) (lf 1925315) (lf 1925315)) (lf 3244369)) (node (node (lf 1515687) (lf 8264852997332330070040) (lf 1515687) (lf 1515687)) (node (lf 13490512069) (lf 936857584546742342) (lf 13490512069) (lf 13490512069)) (lf 139104127393965) (lf 13087408206)))) (node (node (node (node (lf 1597587) (lf 878300893584719896) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 9297942723055982067736) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 6051207673089068548108) (lf 59928551661581) (lf 59928551661581)) (lf 7047094321)) (node (node (lf 9887797121270128132100) (lf 1008900880973979692) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 7822284265248361283614) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 7305739396888977145876) (lf 134704470319301) (lf 134704470319301)) (lf 1139544861982818492)) (node (node (lf 954846693886673028) (lf 138546787237955) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516147) (lf 8265105214304626065460) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 9002902910864219226148) (lf 8389369941) (lf 8389369941)) (lf 3244337)) (node (node (lf 532511) (lf 864791193677463606) (lf 532511) (lf 532511)) (node (lf 565315) (lf 936833944576983060) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9076897063737167347768) (lf 16443547845) (lf 16443547845)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 963877532842246168) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 7379562404179991855128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 7674728317161321299980) (lf 130306155323533) (lf 130306155323533)) (lf 68727329169461)) (node (node (lf 9961593097067773902854) (lf 864790095440904244) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702591025301) (lf 8265105202209998159902) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 6493992586751244533782) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 118207768879251) (lf 819738704729260056) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 8265096213702441074752) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 1153051257985663012) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 10773348927599370608674) (lf 963880281084444744) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377247941) (lf 1062939682415673380) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 8560226107782356140102) (lf 16040911015) (lf 16040911015)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 819741998096760862) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221903) (lf 8265060162915189489688) (lf 131403519221903) (lf 131403519221903)) (node (lf 100948774286038799349235726) (lf 7305649321597894688782) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880279)) (node (node (lf 9731956877) (lf 918841539252813888) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 8265042159511796252716) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839069209) (lf 6789149506826970382372) (lf 5839069209) (lf 5839069209)) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 86871082909726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 8265105231896812109908) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 7674737344151785357360) (lf 843877) (lf 843877)) (lf 3293511)) (node (node (lf 10847144912192639614982) (lf 1135024763506229334) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 1071953478740197424) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071986469458493610) (lf 9076861048134287851600) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 100066498052150))) (node (node (node (lf 1646737) (lf 1008913529518686238) (lf 1646737) (lf 1646737)) (node (lf 12953460911) (lf 9297933719155262193694) (lf 12953460911) (lf 12953460911)) (node (lf 114912656949392) (lf 8781713106670514438158) (lf 114912656949392) (lf 114912656949392)) (lf 1024123)) (node (node (lf 14161207443) (lf 954873085252239432) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 8265042160611307880494) (lf 3825655833) (lf 3825655833)) (node (lf 1827037) (lf 1153018272636338212) (lf 1827037) (lf 1827037)) (lf 3211559)) (node (node (lf 1302683) (lf 864786795630952494) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 1107970729880502284) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1153029269094957112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599)) (node (node (lf 15637880997) (lf 7084324427007554584600) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035269) (lf 1098987171132375110) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930401964) (lf 117657408553027))))) (node (node (node (node (node (lf 1204357) (lf 138549405024380) (lf 1204357) (lf 1204357)) (node (lf 1044936280432230564) (lf 7895981166252251250712) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663051) (lf 1071984265065775208) (lf 1663051) (lf 1663051)) (lf 16040943791)) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766673) (lf 8264925058224903012382) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 6789140490831622602772) (lf 14430150867) (lf 14430150867)) (lf 14020088513050675216444)) (node (node (lf 5704458261) (lf 1135017070347386952) (lf 5704458261) (lf 5704458261)) (node (lf 11511056563710617616408) (lf 1008901980485697582) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827019) (lf 8707691955289546227748) (lf 1827019) (lf 1827019)) (lf 3375405)) (node (node (lf 1279072875734794252) (lf 963865987433283630) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362543153) (lf 882790748645785614) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 1153030368606601272) (lf 7315693605) (lf 7315693605)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 878307490654584856) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 810731501045317656) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 8560027917512914272268) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1657384043480219696)) (node (node (lf 112711552868493) (lf 900815593925050414) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 7896107270340352737310) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 9076626827968315326484) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577847487)) (node (node (lf 1237015) (lf 1135023662652096579) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1008906378532208694) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 8781587017975575740452) (lf 15101305045) (lf 15101305045)) (lf 3359031)) (node (node (lf 794689) (lf 1008906381753581622) (lf 794689) (lf 794689)) (node (lf 1630403) (lf 747682760361295894) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1153030369411907652) (lf 7047274535) (lf 7047274535)) (lf 3424633))) (node (node (node (lf 4764852231) (lf 1134990677303123992) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 8707800028486463782924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664330421)) (node (node (lf 87420906365063) (lf 954870335466537012) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 7822203208151649861676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 8560027923010472411158) (lf 999917328870719638) (lf 999917328870719638)) (lf 3449251)) (node (node (lf 118209782161559) (lf 954846693550620696) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 918844280381472840) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1153035864956862502) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 15369347237) (lf 963882480107700300) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 936839992360697894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 860261) (lf 1153035867104346182) (lf 860261) (lf 860261)) (lf 107212585435160))) (node (node (node (lf 1253511) (lf 900806791725080606) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715618958) (lf 7896161310237346398232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 9002749776382260445198) (lf 53331750412365) (lf 53331750412365)) (lf 1112522164304265398)) (node (node (lf 11879456909) (lf 963875879145463872) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 7084360467899201519662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696345) (lf 9076545771971115532324) (lf 696345) (lf 696345)) (lf 3408159)) (node (node (lf 204823) (lf 783720902826508332) (lf 204823) (lf 204823)) (node (lf 4362592287) (lf 738675560435449868) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 8707800048277673082928) (lf 1876163) (lf 1876163)) (lf 3539277)) (node (node (lf 100617059360903) (lf 6715326495137909162008) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416071) (lf 1062950677531951160) (lf 5436416071) (lf 5436416071)) (node (lf 68726792233005) (lf 9076861061328427384936) (lf 68726792233005) (lf 68726792233005)) (lf 109964250185800)))) (node (node (node (node (lf 1204359) (lf 711652308504789016) (lf 1204359) (lf 1204359)) (node (lf 7181033515) (lf 7084333434206809341976) (lf 7181033515) (lf 7181033515)) (node (lf 15772246155) (lf 140753327317100) (lf 15772246155) (lf 15772246155)) (lf 7449976881)) (node (node (lf 13624270987) (lf 900814494413422636) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 8264952079822667284510) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 8560027921910960783380) (lf 1744981) (lf 1744981)) (lf 141304224719069)) (node (node (lf 83418980840614172431630340) (lf 954875276826345539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719513) (lf 9298167915131978907694) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 7305793448880598712356) (lf 1663131) (lf 1663131)) (lf 3522861)) (node (node (lf 105014031999119) (lf 900818891184865332) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197728433) (lf 1062934733740933134) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906709733) (lf 1153035866164822072) (lf 15906709733) (lf 15906709733)) (lf 3539291))) (node (node (node (lf 1155205) (lf 918841536568459288) (lf 1155205) (lf 1155205)) (node (lf 130303739125901) (lf 9297969744653746339864) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 1153012773467504652) (lf 114912724082829) (lf 114912724082829)) (lf 16577880275)) (node (node (lf 7527046280383705464964) (lf 918841538044854318) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93089501971846011145191444) (lf 8265060166213724373022) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 9002947938064399990804) (lf 1761367) (lf 1761367)) (lf 135255903944894)) (node (node (lf 47832447000599) (lf 1135030262339436640) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564851) (lf 900825483825446976) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 8707908128071660404772) (lf 16980353237) (lf 16980353237)) (lf 3522871)) (node (node (lf 319523) (lf 954868683783176256) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1071941933532561430) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 9002947964452679057476) (lf 7986798631) (lf 7986798631)) (lf 3375485))) (node (node (node (lf 1171591) (lf 878296495940796446) (lf 1171591) (lf 1171591)) (node (lf 61026184060943) (lf 7822320290746845429784) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898083468) (lf 1153055654421626892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041812513849524)) (node (node (lf 96217938911367) (lf 1135006073083625524) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772698647) (lf 7822230229749414133804) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 7674737329858134196246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 118208171532423) (lf 774706006990356510) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 8265105225299742343240) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490641) (lf 8781478938181588418608) (lf 141302345490641) (lf 141302345490641)) (lf 3227973)) (node (node (lf 125905692565637) (lf 117657408553038) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 1098969578946330662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 9003074066341757288518) (lf 128108541542600) (lf 128108541542600)) (lf 94568939913260))) (node (node (node (lf 1187973) (lf 89620801503262) (lf 1187973) (lf 1187973)) (node (lf 3288719405) (lf 9298122867041077215256) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 7305703364793423233038) (lf 5436448841) (lf 5436448841)) (lf 974953)) (node (node (lf 1204243) (lf 1135012670153392192) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792315561036808216) (lf 7305703376888051138596) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3178789)) (node (node (lf 3825410069) (lf 900814493138354220) (lf 3825410069) (lf 3825410069)) (node (lf 12953575607) (lf 882790748511567884) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 9076861030542101807152) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 1368229) (lf 711652309242986520) (lf 1368229) (lf 1368229)) (node (lf 57729796874309) (lf 1062957274601717828) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590605) (lf 9076897092324469669996) (lf 139104127590605) (lf 139104127590605)) (lf 112163273441356)))) (node (node (node (node (lf 1335435) (lf 783715955561054232) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 7822203197156533583896) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 6051198665889813790732) (lf 59928820162629) (lf 59928820162629)) (lf 7315726417)) (node (node (lf 3020005387) (lf 94568939372588) (lf 3020005387) (lf 3020005387)) (node (lf 12282388627) (lf 7379562407478526738462) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 7674638249566820237332) (lf 5704818709) (lf 5704818709)) (lf 1153060609204256956)) (node (node (lf 117110136316053) (lf 116553870327875) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 8265042163909842763828) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 8560181053094384680996) (lf 8389402717) (lf 8389402717)) (lf 3457327)) (node (node (lf 999903581552459926) (lf 963869285968166964) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 792718756500865044) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443613413) (lf 9003074058645175894072) (lf 16443613413) (lf 16443613413)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 954846689523949592) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 819738700300075032) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 9002803818478277361676) (lf 130306155323589) (lf 130306155323589)) (lf 8389566549)) (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 1008893184392675358) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667543) (lf 1153051256911921172) (lf 7986667543) (lf 7986667543)) (lf 141304224555201)) (node (node (lf 84023517546404981246148614) (lf 774702708455473176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 918839882334961728) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1153049058962374692) (lf 6510338127) (lf 6510338127)) (lf 3440955)) (node (node (lf 1466531) (lf 918844284810657864) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 882795697320525860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 9076861041537218084932) (lf 15638257863) (lf 15638257863)) (lf 3473789))) (node (node (node (lf 10134610055) (lf 810737553727979550) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 918817892102406168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806735) (lf 6493992582353198022670) (lf 61028331806735) (lf 61028331806735)) (lf 2023543)) (node (node (lf 783713206245908618) (lf 900825483422752832) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407855638) (lf 8265006130714777223212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272585) (lf 9076734915458884042774) (lf 6510272585) (lf 6510272585)) (lf 3244303)) (node (node (lf 7896026205551489900690) (lf 864777999537930270) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980123837) (lf 9298167931624653324364) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 7674728336952530599984) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211591)) (node (node (lf 56628540203047) (lf 1008922874427998292) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 936845489918836784) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943819) (lf 9003056057440805912656) (lf 16040943819) (lf 16040943819)) (lf 107214061830190))) (node (node (node (lf 1646725) (lf 963859941058854942) (lf 1646725) (lf 1646725)) (node (lf 11879702701) (lf 7822194193255813709854) (lf 11879702701) (lf 11879702701)) (node (lf 114912724066449) (lf 8560181040999756775438) (lf 114912724066449) (lf 114912724066449)) (lf 958521)) (node (node (lf 12013707411) (lf 109962102161480) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 7896071250339426730030) (lf 3825655861) (lf 3825655861)) (node (lf 1007699) (lf 8781442902787499622436) (lf 1007699) (lf 1007699)) (lf 3309861)) (node (node (lf 12416393367) (lf 963864887921655852) (lf 12416393367) (lf 12416393367)) (node (lf 12819292335) (lf 1062934733606715404) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 8560172056890246201400) (lf 1925283) (lf 1925283)) (lf 3424597)) (node (node (lf 1908903) (lf 9297870665461944008728) (lf 1908903) (lf 1908903)) (node (lf 128107132035271) (lf 1044943975603830854) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930598604) (lf 116557896908867)))) (node (node (node (node (lf 7158066364012550996100) (lf 819744752580083736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 6715425574329711493144) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 6789140486433576091660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1657385143260479568)) (node (node (lf 95117487743115) (lf 1008913530458210348) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579237) (lf 7896071241543333707806) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 8560117993903508357140) (lf 134705007206597) (lf 134705007206597)) (lf 17249001711)) (node (node (lf 954862087250813074) (lf 963886874261880899) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516139) (lf 9298167918430513791028) (lf 516139) (lf 516139)) (node (lf 761941) (lf 9076689887159191650340) (lf 761941) (lf 761941)) (lf 3375413)) (node (node (lf 794655) (lf 900819990696493110) (lf 794655) (lf 794655)) (node (lf 581699) (lf 1044920335634071572) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 7674737355146901635140) (lf 16443547813) (lf 16443547813)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 1008895936929988632) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 7527136356769936703512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 8707754992490189996044) (lf 130306960629957) (lf 130306960629957)) (lf 139104664576213)) (node (node (lf 9961593105863866925062) (lf 900818892459933748) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702322458773) (lf 9298122870339612098590) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 6789140491931134230550) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 87421443301511) (lf 864774701003046936) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 9298113881832055013440) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1153055656032239652) (lf 15101321431) (lf 15101321431)) (lf 3375425)) (node (node (lf 10773348923200854310916) (lf 1008916277358231624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1071946881670430756) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 8707800060372300988486) (lf 16577781959) (lf 16577781959)) (lf 109962102112323))) (node (node (node (lf 13355901063) (lf 864780749256523806) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 9298077831044803428376) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364581849158054887438) (lf 7674584203072756809742) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16577880247)) (node (node (lf 97316511015053) (lf 105564055650368) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669463) (lf 8265060173910305767468) (lf 135802102669463) (lf 135802102669463)) (node (lf 712729) (lf 7305658340891777351716) (lf 712729) (lf 712729)) (lf 3391773)) (node (node (lf 1253401) (lf 954849992085504030) (lf 1253401) (lf 1253401)) (node (lf 1135012671898681516) (lf 9298167936022699835476) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106994141370981130044981282) (lf 8560181059691454447664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663)) (node (node (lf 12282355879) (lf 1135030261064368224) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1098975076504469552) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1153051260938453072) (lf 1941613) (lf 1941613)) (lf 105564056191040))) (node (node (node (lf 1646745) (lf 1134996726899245086) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 6641611579735509680158) (lf 11879702673) (lf 11879702673)) (node (lf 123159329734800) (lf 9076861011850404134926) (lf 123159329734800) (lf 123159329734800)) (lf 1007731)) (node (node (lf 14161436819) (lf 963880277192015939) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 7822338317239982850094) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 7231952429390097743908) (lf 1810643) (lf 1810643)) (lf 3227943)) (node (node (lf 1269907) (lf 900815592649981998) (lf 1269907) (lf 1269907)) (node (lf 1564847) (lf 698140415144149006) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 7674737348549831868472) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 1908901) (lf 7379472332187444281368) (lf 1908901) (lf 1908901)) (node (lf 14027399365) (lf 1044949473161969744) (lf 14027399365) (lf 14027399365)) (lf 9298226494919463764140) (lf 117660831580246))))))
set_option maxRecDepth 524288 in
private def p24263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43d987129d93021c0554ec78c521932762c087015e14a475c8eb29d8715042a94ec186ee0b9275fc57b003d3af607a81549b1b36346eb86771b1106fe0d68025044e06fa6c6c6790cea3632756c0f5024138961928ead0f5d17060be8e250a2107ae0d985c103d53aee35a85588ab70a0c1aa8375072d15662ad84fd0ab11cee19287490e751cae3d4872a9d73150c2a94eb7810e02b275ac18101593ace04380d29d6306d4109801e9d5f37ec11c4ea985a2077274bc5b1079f0e7c1e74d9d8cea19e46ce4e37873e01341e84e03836616f42be4b9f8496260a5bec1fb047527664ec899b0c6e26524ecc6390c76276238ec7a50e391dde007801501a51a8e22a89b8887f1ea43bb44318cfa380a119c57d0c5e1442117c5970d1a17dc117843f0d46154c2cb868d0bee17e411784410d461a7c3528431173e0cb419c83370d722df474b8eaf072608cc16084a11d512df632a84a1050638dc3378b7c9c6f060c5cb861d17392e7e21f84410d1a165c75886550772128471b8b9f03062dd2758c3390d1a389c2a982830d713abe1aa82bb072208ea74bc35504f23a5c7424ead8f7a1cca3d3c36507111b1e36387a69d570d143154ea98c9615b43054ea7873a0eca752c7ab0ea93a8e0cf89e29d43140c28784469d3706b40df468592ae066c49f462b8cfa1a1224ec935033a24fa221c2610c1510d633e834b0d090ad62d985ce845f165c34685f70bf21a8c352822f02fe0cb4281850d0a1e154c22386b9046a02a41c98dfb0caa129411cc319023508be35286a30b2e1a342fc85f7093a08d421a8443045e08e42a9851106761ae43158393056a193224ec6a50d46165c34685f70bf212742b6862d1d3614a429686b90caa0d5419d822d1bf53a7e1ce858107de0eca74ec6d30de53a6e35286a30aa61ae41aa8e998c16084419d449d8d1a165c325864d0a5a0d642a984470d72142c25282bd05720e4c116833a88631a342cb8431087e1a8c288862b093a192a74bc2bb04753a5631585109d27191c34c4e9181ea047205ac54907021ab2058c0b1000a02d2709c3791c253a3e29683b9088d3a362a286650d5518fe321863f0af93a261a785e70d11065e0be819689e70dd42a086b50d5616e41ab852b0d36174409244298a823a22211c42309e610a2745c5210bc2380a744c6b51d0f0dd4356439b8a621a6a092c6990d3618a42cb857c823f047c003812487330e6c19383988d7f000435f86bc87bb017c1ee4e8584f238ca1eec3a7098616fc1ee4e8386fe1aba740c583037d127e24e849f0a2139fe31482df0ccd39f614c833a9cf714b42254e79802a055273bc0f502b139d61d281b10082007a739c4870a212e465c885109ce31e443a846f18f5a1bc2737c6290ccd39b61fb86f98b6e39a2361c6c30df139ae00f80938302024a3c1c7970f050f5e1d383d69cd30e9c1ec4e678b86098a730c3a71cc139960e2801e9cc71da43d74e618b860f6272fc0f502a5397623a8552822b044408a801e9cb715cc3264e598422099272bc52d094939562df8e53874e0f72727c3191c9d394618c83551c9f0a0c1c94e4d874e170c1ee46d38f4a1b4a3bfc7070ed31ef43b446db8f2e1b6a392c6290c951b3636687248ef71eb43a6476f8f7a1dea364c6c90edd1c263d987088e5b12ec3bf87930e591db639587a90ed9392e3a887910ded39261aa8e0c8f031d343d687809c8f05f40c080d29c8b18e41a586869c8717442fc4e4184fa38c271fc7230f521ed271ec21104c538ee2da85ce9c7308442f981c7047938de2c8864d0ada173a71ace1f0bc61edc311879d8d921e7270fc34d1c3d38ce1aa83929c5f0d247174e3186320e4a6fcc3151bf138a60da81b70675383610882408e23103428846cf86ba17d434e46c59c1a11e423a854f0d621ad438886c513521b3c7144e158cfa3852367c343060227044cf867d0a4a18e434387af0d9e1c9c5768e1902fa065c09381431c5a196c4de4e2f8cfa149431c86869c5b0d8c70b4e2988ea11e4716847908ea38a44c74e2d9c5a27042f1896e8dbf1ecc36f4e2d868627044cf896f0cfa14941b182fb04e61a24715cdfd071138a61ac821104ee070c713843d0479389e0e183590475066606781989c4b03f40cb47218f661c82711c3a9075614423f2c7e70fca007a710c28f0565380670086269c3f14942f186889c3b08441ac833a9c3719f4180863907121a146fecdff0e811c4638886c59c3626a2278c67d069e178c31187990f361b3c36287690f621a242788dfc9c3738647098aec8e231c444d48e19833a2562388c17d032e066405b89a90e222bb60d189408e232bb40a1871095db0d941b18aec8e23267c17d8127137227044bf89bd0c0a0d14138865b07121cfc36787110e4e095c19082d69c2f0a3c16b4e158a4a1a1a709c17d0282065a708c5910b9d383e2ce83c48df71bbc06cc7ab0df5035e06b800d01b1383623c84750d6a38323a3c6cd0e8d1c6e366871a9c1b26a40ce838112b11c5e3cf87169c171ef43884e0981ea007a703c17d0331381624384a69c07188c3448e018f3637fe3d987b08dcb1ef437246eb8f261baa6fec4f308c137ee1898df986a60e4a371c31f04551b2e36586e29bef311c61a860f189137d62b9856b02fa065c0a181410ccd189613886050c4937ce2ee83390a21) (q (ReplayFast.packedGroup 6 0x187468b4d29948e06744fa4d2787e60f9c68b47bd8b860f6a3d9c5b707b51eae0b98d2a8f53388c69447a5808a3b723cfc67d1d151e5633e8e348e9b16a43a6422f8ba208ba171c3a51df9017602e82e28f27013477041ad835a3a023c8c67d1d1113ce27984288d1719f434541bd835a06f20ddc1ad037507060d681c087630e741d843b7873a0eda3c7c2f31c5907660d781d887a30e7c1e841db835e076a0ccc37d03311e3613b8e388f1719f470f47878cfa3912343c67d0d0d0f4e1cf83d28d1319f4344474987e2349a397c7490e5d1cde3c987368ee31e4c3b847658f261d92360c7910d811d763c8875c8dab1e4436a47638f3e1d8a079c7a901e51c8e3d487228e6b1ecc39a46bb8f661aea39cc7bd0e711c9e3de87268eeb1e943ba40018f5600022afc7950abd13ee3c784fa8f0b1e2c27d47398f0a13ea39bc78d09f51cd63c384fa864b1cdc19246d98e720c9235dc735064903ce36c80f280031aec00046c18d820002773c68d0b2e3b9a780c5b1009a11541e74ecb809a3c12176c3a705d90b2e1d382ca8b0f06c476541bf8b0e06fa74bc04d1d2d3b4e2a08ed29d0b0dc47424219836a0862208c3a9082107460d881d087830e941e043c7874a0f1a1edc3a707b50a6e0db829a891b0eac246419582fa06520c9c17d032538561a88e1487870e941e14c5f8b7e317a116c1b504593a361bd8e8c8d9f14c43674eff808e013462a4efd88720f0a77cc33506620b9a778c48709893bbe09d801e9dd3030c00f424581ea3bba11fc23f06560912771c3f51cd13a5602a8e529a4f00ac74a4d038b7639a239ec5d10bed096e2cc825a85c703d4171418f831e19e43378d271a051c1639e87049a5b0b34257815885c70b8c0ac4d2b80623a42693cd2b1a5a063c34f8d270c263bc2760c0e101a53aa62dc85d10af91afe35f87569d2b0e742c08ee29c9b0e7c78d4d299d2a144407e848c9a4b018472640f981f21442691c1af04a6076a1dac39d076907760d781dc9a2b06bc2d38ea8845b17541164d1186b60cea3a6c1af0e9a094c77c4cf18b2e3c1a3c4c1af1dd11df627d877d0f521e22670c5a70f593316314859d1e1d32362e9851098bf0e9c02f84c307b5309629684a6946716dc1ec418f9466348c2db818f07be0f661d3805507b128ce69182051a2a340c6918f0b031e0f8c6888d230b260f7c2e747518a82155a399c7bd0e660c920c7c18f1a4608143a8475593d61d5450847ad835e3c023aac37d03251d4603380531a060144662804f02d201ac6708d03198a0b3c62f8a33040633c41258ec114211d362d48459079d16b62b9860a895b0dd46fd418f9a46063c1d385b707f60f62254c4a909fe12b22c2c04d0b59063e6918205031d0f161d283c4831f063c0b88d02831f16140c74589879e02fc36b87588b0b15fc68181f7040633846788f210b96100403f807d1a221f1c3e185850b1219cc6928d291a5618a42be85d10baa349c126893906fe098a0c7cd150e9a3bfc0c78cc48d7b158c30543b38a16141c262418f984a340c1cf81f704063384026818f0b9610042e68d110cee19cc6948d2d1a5618a41d987510e961e443d587030eaa3bf21d9c02707660ed420e848f1e0e34920c7cc25031e25040b987ac831f33c4681806f00f21af462f8387147a32341978327031e0dbc5198e5f05ee0b045114c8d9a0633c41c38a3d1bf619543d6c18319191af62d8804d035e0e7c125808503b63b7437e870503121eb439e86bd0ebe0f442578ebd02aa3234077802300013bfe77f8d149e1716d47854ec19d820ddc19a82609dff012c681839f03ee33840d785b1059e3c740ee4eb794663c641c38a3c8e9b34540fb8ce10b6201340d7802f1a06080c6788f21080201f468886731a5634b43a681db049a3bfa3a6c5b1009a0e7c37e87050f5a1cf43a6875f07a20f3c26983b10d3e104c69384591d6e317a790cd030ce619dc6958d290b6a384278fc32b04c13c76382873d0ebe3c6e25a83d09e330dbc172832907253aa616781dc84b70e9401d825a8b5b16b477581af1d513c5e15e811e9e2b18c419d4f138ade15c400f4f11848e0352770c39f05a63b847828eeb9dd61d7212dc441078508b612d822d011a0862787c4a1057a1942786c08701be0352754c5af1d513c2e3398d2a9e130dfc19d4e778ba2182a0bac1751ced133626685f69e0f18a4346864a9e0b06bc2d881dc9e070e042a486aa9e03092c0ed4eff8d3e349a77ec39f035e16c40ee83d1059a12bc3334efb848e036a77cc75d1dd6076a2d6c39f0b5a12cc1e84ef787023bd62a481969de71dec3ab4ef1840233c2777c2bd02413bb633385b908513bae3c88702846b141c22240af846a11040574ee9849a076a773c5f9099b15cc32544cb899614142664e6180c23982772c48709913b8e24b83b49c1f0e947074ee18b5a12e41e842ed8b7e01541ed42eb85d60cbc17641358086062c09a4edf86ea37e276ec1af0496076c05d8edb8dfe1b5e3d286d68f2f001c00181528dbb1e5c36e42cb80b60f62163c2cb06520b1a76cc5271daf14fc2a94ed58286151c264415b88ea193a0abc15b001e055a32ac0f50235193e29385528c0319542b2864e8bfb18042b185fc9da70c9c768c6b10d593b3e3db870b8f3e1c2a387c7490e1d3b3610582569d9716840e847b184ae) (ReplayFast.packedGroup 6 0x11b40b28d2794a63ce44f54ce199c2064c1bc8a4d169204bc5914ce193d62a9c0978ce102ca3372670cf2b19c2021461149b9998611544dc82891e1d332666386111991316e01a8593078530460b289448f07092c71a40bf831e316c05f818f07ae1e0a05fc18f017e008c23983d71e363b840c58c111e0a063c1018d2698233b840b28d27126a080c0c98c1106e60e1c49f499f83ee391463046a38d46330c6808cdf03160b3c4ac8f31133d322e1b9819288e70f5c6458c5d0046314c25a847300f226f268ac0471a2a32ea645c3d708e6008c03c8c8a9a3b32ec0228cc31a2b3c9465e4c8b831e34540c58e0f1e722562628cefd18b107766288c8b059e077268ac6a3198507767408c8b0b4e01140ee87030eba3c040c58cc299830b3c7954473831e02fc0c7847318b73cd402a87b31db530461f38cee88e711cc12d818f07ae30440738e8a9823063c0118ee10316343c7934783840a349a35fce971d3d11ce35f8023031e02fc2398c1118b6314c6608c5d009612d468a8c61031e02fc3c14d15804e169474f8ef307a1330602a87b31a3a31823bac4a50eb7142c2234473831e11cc79986bf017e008c3ba818b19821d6c687c5490329330679c807912b130765a58f3915491dd60c78c1d198633042a6845508322d2c5a38529088e1d3e283855288e70f5c0c786bf017e008c239877502f21d3c0218d0f1a2e308c68080271d3e1d2c06c8d1519be07cc6954775831e008c35f80bf07ae11cc744874f88aa12d45a44473983a331c6618cc10a9a115420c80271d3e11cc3ba874e9997331c65f867119951d6e0c5854d155102fe70f80550f6602fa35fc0230d7e38e40c7875b18c21e0e0118c531e66317425a89bd040603b23adcc53006a057c68e8c5d009612d42d283d10eb61e0c2a684ef0cea123c7834d1d85da19bc63446bf9e16081471c8f0b031e00d4799802302f6128435f8d010cee3472785c3d71c72008c0c78f3702f23c2c2ac8f391e7611547444f3b93722a940768391033a2cba79cc54303293c2e0c78e391d1211547854f37831e0f5c71c86bf1e5f345c33c8d009c1f15344df4d1b88ae115468d44a18942383a1ebc05507ad3c7678e8d0b0cde341271cc18f1c723cbc7998f3587ce3172799c0550f653cbe0338e39006a164c1e183c5074a008c10280791e5d3cc61bc81929e5f063c3d98ee10a5a05ec0c581111e4e064c0ca8eb90662141c049801f0a9a2002793c18f08d6257278dc3e71a013b861f38cc29c73063c71c80551a4d3b765dc85109d03062c6634c8b831632ea628c18b197d0b4616782d1199502ee0ee86c10e05008e0288023000e3a040ac82cd02aa062476e8c8b0f6600c4017818f00de080c0fb82051dc202ec22a8c5118b205ac4a040bb98ba308c67780bb19bd3b86011806f1dba26e2740cedd00a2322c3d98023006200bc740818e9dbb014464587b3004600d470f818e81770214022824b01753a5e000874a9d0301b476e4c8b804600bc01a8021000e01440c7807302b20b347408c8b18c231746088c5b1d3e1d2c06c8ecb18aa391630e81f318ad322e740818f00a2008c01a800700e60564722806f00621a8c6458941020a263c1848291058234041a9830513513a0602883d69c8b0f5c67fcf271a2e0fbc6874ce1808a02f436b86ff03ba3b2c2d38d16817f0fcc1f68d12804701440c78e8107ae008c10181f7040a33ac66e8c591a0216c4022824b08aa076c79286ff07c21b5c67f80bf0b2602141e18c1f0882186c683402380a2063c7408e45004633841eb818f1dc234aa670c05107ae33840118e9703ea341430e8cea9d2f0f5c6958a4d0a9a05b45a58f1b18a133860bb8c591a021afe22a86be804701441eb820103e631646808cdd08aa3cac16686bf0102056407780f500451afe03c89b887b701146704023840207cc0738c591a0a321c66e8c1f035e011404280230c2234241ed8d01073e1afc74b43db8b760f6a76dc3f318c10306022824b03b63b6c0604f2d8c3a18546984f2b9d2e3bae7758eca9e53163c2e740bb81763b6c0ec4e9f88323a7a793c3e907c2344a792c5b1049638b474b4f1d8ce63c72697c61d0c3634ba78ec6791a693c2e2a68b4a9e0b03b412d8e8b87ce3a2c6774ee188aa315c30e8c609d0301447408ee11e0a01e478e8f0a98a33bfc6428c5119063c8e78085b11e43092c71641a9949a2cbc0d48b4a9e3b063c2a6817114a62934528855918ca1154259869f18d13c2e1eb8cef070e063c2a6817114a63aec51e4f059dc23a040c7805107ae26e4782845518ae15341c389bf1d7626a2782c2f119de0e1c2a689a91e1626fa770ce81031e01441eb8f0501da0f9c1eb8ee119dd3c6e07a8ebd02b20de478cc5431c0d3c2e35a83989dc33b8470f4f0580a202040b98e1f07ce33bc645818318463b8612d8e8b8c363462740c051031e080c7408f0500f2039c1448ee11e1e11542368f190a823c2c7454f1994a6068c5994f0f949a068c5974ee187ae3b82785c0f51d7a05641bc8e069e0b01441eb8f049e0f0f142ce8c669e0b063c77089b908aa3bf633c8c609dc319e468b4edd93723a2422a8e8b98a2060c6084e899846060c6454c6588aa114c6324e81840639160288e3987ae349c0c74e35817e3b6c0ed4e2d8ebe1c140ed4e1f87da0f9c6874d2b99de))) (q (ReplayFast.packedGroup 6 0xb1c37a859d0db60f14247810e8daf163474d8e4b076905be1f683f107c6377436b8de682d30fec1fc81931bcd020e0008c7f00fe0f7c0278cd90f7a35bc0b78d4902d236640fd82051a76379c0128221035a1bbc0418dd107f2064e30e8ddc82d30bc40b482cf05d624f20b7c0950f7a1e946b74001812a33643de8d6f010a05bc000818900fe064c6a487a583ea07bc6cc8d3b047e05a4110893683271ef46b787a50b62169c6e883fb1bcd00060b7807f02de021466c80430002374426584b502ce2522000c09507ea0fec1fc8db71bce37740b2839d004e106455287e912b6250c3a58129000105be3de8d6f012a33640c9816f1646132c02a8081006600c469d823f196a08840b18936964733642c384ed09b625222c3c9bd128204b44ac416f8b0e05bc4de84df128105be66c83d71ba20fac0b78de7154f08146cc458799b2132c2a38055099202042438035006236dc65a849702c6251a0c9c7bd1ade02dc04a8cd9030632d401881791b320e1c0c5819312b2255c2c3835507260cc412045878f7a35bc66c818b070e255c5538d3b06ea37e42c381ff1b6e0fc46f341938326065479c83730a8e26a44d984d713612a9e05b80950372088411f896d1916253a519c3f90b0927566818dec933f0fcc1f38de70f8328cc6e847bd840608043c9c4491bcd1e0e09383c908aa12d426589ce8d471a8c65a46d79cda374235fc6791bcd1a8e33c81791b31184612e80d48b97013c1fc8ddd0c3a35bc3088ded04ba3c322c2cddd089f18746b78201089319e46cc416588921404227413181b20b44765801502c9020e2d8804d035e0e7c06c8ea505a23b2c1e8808302620002168c5b1009a0364117cf1103b502be07a8ee91d79012e0258e4c8047008c057899f031d07ce187839282df12d42c2405d8c3a184467b4023815e07d40c785cb08aa02bc01181f703e601f403f82d10c3a34140b7805d1a6a19b411742d199e633ac33882d082df3044663405d80ba05ba350c56b0bed172e05786a10b9607dc68b46a1815e17142e581f51e5d172e69280ae8b5f16cc73b422f9a6634dc697822f1e5904d607881348b0b05a44a44473896a273a16ec37b0675099e295869483530b740ac40c1857a128a05fc5bb1ca502be01183df031e01f405783fb0406172c10280bf19ba336c3398ce719d21a7c30a8ce4817f063c05f8c5918ba19dc3398c6718d231ac314869f0cce319435140bf831e02fc12587551a0219cc35f8d210d3e1a8468d8267130502fe6778ceb0b0a1b5c35f40af804601ac03f807d00ee0f7c0c780af08e631846718cf30eaa345c1fa81a9017e16bc67187551a2e06a474080c0817f02fc2d7c5ab0b5e34c469a869f1a6d02fe02280c10f06062404281551d7a309c07e80bf09ce13ac26f89d513b61d6629384a48eab01147914473831e02bc239474d89d613644a446d7808a33bc67e874d0d3e33da35fc0451a3e3c8c67d44738cde0b46308861d19ee33ec34f8cfc815f008c03583df031e080405782d118c2338c68286bf08e6345a35fc45519810b4610082d1015e008c0c786d704021afa36bc04304020f7c33c86d71a021e4c3a68d0b1a121a7c68646d780d611ce72a8f1c815f08040578c5085a319e462c40af8402008c1ef818f015e32ec65f8473198611547958cc905a21a7c6664473840201ac72a8cca815f008c23980af08091afe66e86110ce23394674869f19cd185e1c080bd8a92381a057c473017a0804011806b00fe01f41ef818f015e345c6718d0508aa3cac166815901ea05be647816f128902be100806b00fe01f403b83df031e19e46808cdd08aa3cac1668159002a02bc30b8d0688e708041ee8f1c83bb14a422240bf9a26005407a80fd191e125c4a384a50a5a02b205ec201004601fc1ef818f017e02f41ef807f0cf2077205ecd0119ba02f460f41dd9a2e338c61380bd808a021422a8f011e561d6416686d702ae062405e40bf8402008c035807f00fa01dc0c783f5017d06a622b8e530b7634c20b2c2cd02b102fe1d380bf02ca03d475e815906f2394c1ee8e070ae23be42838e6a82cb05b40b88c86817f0e9c3e180bf02aa056400f837907ba381c77c8507012502fe3e087c501de03d407e80bf02ca320c60b8c8f008a021401386be82cb02fc24b8947094a149c2a6894a817f30840c18c888047063c0d4899f035207dc0c7802308e602fc0d4875500a61ef40fa81f303ba33bc0b28d00954b009c74f4165831605941c389eb191628f23aaccc703e6187465e41a9817e11cc01181a90eaa2a941028c5518a631641678c5702ca3ada0eec18f08aa0774526475588e6063c01180bf03522a94102875508aa3454553820519ba05945264aa7808e3c946608cea8eab08147998cdf19de34041258bb91986062c0b28754954b080c0d441dd969204bc0968b231e622a920d4c1a903ba318462b89b98c3a063a0eec1a918c2008c05f8473031e314c62a81dd18ba080462c8165040231643c98c69198231942dc894104fe39dc30b8c6283bb0bb46348671040231620d4c3d7017e11cc01181dd031e06a422a8d2a8353063c4dc818b1a56293455381931e720dcc0d44aa7954e04bc7958ce30c3a336a4dcccc308aa34720eec3d7017e11cc01181dd031d1a8e1668f2a83bb08044dc81dd0d46039c67084551a02) (q (ReplayFast.packedGroup 6 0x1d943dc44a188221442227c7b70ec61092224c23b042a17da183c1df04c10b8e1b7830f072902be2c680ae85a316442c98db4859f015c70442458b62076a117c6510c960a4468841d984ae1c5c36c41bb8a821aaa0d6c05b1a0506ae39987070455064e2b685ac8263168409841898a8e381a0b7c62d053505a62c180ae8083168402083c6826f176410c41358ae6158c328413180820f12090c5ab0f11043e154858b038103c620585dc81df0f843aa40af804a088474d402b80560a9c0e0408389fa1322023c3591c1900a60538164800300040878d3a800300043de8d6f0052011c0718ddd026a000402380e31bba00a406e87bd037208fc6b78c4b0442020c6e883e70a9a013c01a83a50262223c56e8cd900f204840b68cb5015e3b643d54083809e1ef41fa8d031ade377430a8dec808f00a43de8d6f01de336402881371bba0ffc0238dd1010603c46f3408387fe1be2023cc7f000204dc6ee80e9189602143de8d6f044200940dc823f00520ffc02381691bce316c209809d0da21b5406c86f71d3615743d6808282d306b42d283eb0dde3a9403c83d109be27fa09bc0ef19b231fc014813700a21ef46b7844f1bce1be46e883e70eaa020a077cc7f005203bc6ee813702d2379c0b7818907ce1f020c4c54d0316049c60e416f88aa1f020b4c0ef0b0904de3de8d6f026b100430e8de68263049c6e884cb096a0f9c56d41219bba267c4ff40ef824e31fc01481b900021ef46b780e907fe312c11f822102ce062c03c89e113fe065479c85471412135c5034029800201e401440438a0a154a014c02919b203bc6ee8167008503be0148cd91b6e06e400087bd1ade03a4625823f0442059c03e806302de27fa021cdb707da00a466c80010f7a010c06e8c7f0316153403e8d268087118c6db81b91ade312c11f81650442106450040299b6e00043de8d6f00a200a40218c4b01d237741f6854d01de36641c3817102421bb439881ab031204d465a8173026104d6016858d02720a9c3a986c3038104c632a8e5f053a0b341834121805a16343bd86f102720ed40e08cb5091e0a7409a8eac81df37743de8d6f0c3a08146f340438f7a35bc0148051005a16341108e9b0dee39c40b78139076a32d424781731d2100a603780018f7a35bc0218dd1021e34ec0008021006a00c40178db7196a312c1f1849704421b5a000c0010086374408781311bce014401483df07ce0f8c0408ddd1b6e05cc2c98cb505c6060c62540298002010c6e8810f0262379c69d80510f7a35bc077855d0afe16342c58db71bde100409b84a103ee32d46a48029009a04840dd86ef01b21eb463f818305a2021c62541218436088462582e31bba1d542a68c7f1d8a26fa077c1311bce34ec0778169024236dc07a802d196a04e43a986c303820a9c55340ef8262379c69d87bd1ade0a74077817302ee32d416380290b22070437786f701b239c409c8db7080207dc15a8d491bda01342d887888273125c1da40ef80a21ef46b7808103ee100c2008d491bba36dc02685b10eaa00b463f81c101de1bba090c05102721bf43ab81691b6e00b409087530d86070409a81f71a9201342d88ecb1a5a0f4209ac17302ee04d20b4c401026e263a09cc0510ef61bc40908db7080204dc04081c102e600a465a4121805a0ed42478497196a05cc090413780a21004040820502e604d66cc82a7196904c669d81350262112209ac7bd1ade008401a8031005e36dc65a8c4b092e088409b413182ee0fac2d280510f7a35bc04081f51a92013433a8def026236dc1ff8192826304c42478497048a32d2098c02d0b0604dc1da874b01b209bc0ed40ef9d4a04c425783d08087000402887bd1ade010c0108035006600c40178db71a7632d46258497044204d411080ef026f0fc436b413587be1b5a021c0010f7a35bc0b4804281df1be46f3404380a202040bb8d990d7e014437c40018f7a35bc66c8001189600bc0778c7f008604dc6e88055026a379c1fd81f70f6602046a484af02be08141258d99059e076438086dd031604e209ac1350b4e1bd46a44135826e374409a84af14660f5a09ac1371ba2015466c80ef18fe010c0008c4b005e1ef46b786f51a92092c0ed86fd0e021dec36e8a330102057c1178db7026a05e42508d9c845f1d24351413799b203bc63f8001189608bc2e584b5008600bc3de8d6f049616c43828de71e4204da09ac135196904de25a83d1026e0f8c6ee8db70b260b8a382c5b107d638b41e8422f99b212d463f80430f7a35bc1ef822f1bce16941e8875f0e0a1e0c3d68d488f0708bc6f386f583ea1122117ccd918fe100c3c18ddc81df00046258cd901de08bc2e5cd4903ea07dc3c9422f87be08bc6e883fb0b96379a117c049010e013c25a85b107a21d7c382822e81df33640008c4b009e1ef46b780ef1b3208146f380f11ba2132c1f586db896a26f2078c61313a903be027802f0102057c0438cd90cf219dc6f38def03ee16446a48049059e03c438086dd01de173a09bc4b507ce0f42077c56f0ae216dc00f8dd101de12d409b40f19e220762041c1f71a91000666c800118fe020c078810f83f607fc3c940f1809e02543de8d6f1a7608fc012822112de05bc6db8035010203c46cc8179030632d2078c15f006a03c425086771bdd03c61788d3b196a03c415389690376) (ReplayFast.packedGroup 6 0x1f447a467187ca07fc5ec461b978a092c5c3441596d22d8c5b3824b0446347a1e7c3cf065a0ce4120867102fe060420a8223044a2d9c0d8801f1146186c5b948a387b615d42b7844386720ccc2214415865a0ce412083cf082a140c287844d11462262446cdfb033a2232451c17f065a140c0c08b61003e1784451869b0d661ac444681a7113d2d8619685030bc2228434d86b30d62222c0d3889a913305fc0c08893112a007a20bc8990836105c5b7489996e610745f548859c8e05fc0c0817d102b221400f884f00f2066c40a488582fa212c03c86fd8336204a378c17d1132225442780b9170e10745b14415865a0ce4120817f03020e9400f8885030205fc1d2801f0ad2143c28183c3089606040bf83a5003e15dc2b8833307b6344c30543db81c6391a1e7c32d06720904338817f03022ddc5e583cf003e06c42b48571177a088420a8bef1dc62fe45b083db0dfa1bc40b485cf18092d8619683390482221603e87ce882b0cb419c8241179606c45de8b77044215c405786ef01b21f3c1ed8bf900fa39a21edc18102fa16c402683da879f0cb419c82410ce22f2c5bb8603030205f41d283a717de2fe401385b1009a0f3c5de82210b1a3a6c20a86ee879f0f3c28dc1ff1809105606c83db8f5a076c77d8b8e879f2f2c1d38bf9009a16c41d28bef004e2d8419c833307ca16041ed8e710eba0ed47538aa5079e0f4428d8415090a14e439a876b08c202dc1258261013622121edc04d0b6206040be870307b6076c30e8b8f048e3004068c0e301a119c60bf81810366007c6908b771a4a2ef40f681f117ce30143388c0f0d3e3032692c221112322440fb8c0491231f4c1d38bf9074a2fbc1f2807d11213486281850f074a11346928223112a34ac0fb8d209a570e9420e861903ee2fb2692c3a51a4a089444a841d176e07c4693c61917d934965b381f11a4318645ba4d1f82fe06044428883003d34761118b669a3714bc1ad8e929a2f16642cb84a29a2b175c2884d13836a06cc130414f8296053c00f4d11890e1292685c5150f65190632086450af934261bc854702a2065a682c56d0ac21942680c54702860652630c5470286065a283c50b0a0e13223c4c19f12ad1e0e33e8c608d831b043c4878299cf0d041368ce699b3151435547898d8233643c44ce7841608aa66cc07919b1339623c8ec299c7121439c4ce18d8a11f2630cc610d110ba633282e899bf0dfc3564cdd868209cc1c44cd9833a26a2665c3750d6a3322511c52b1445275628b878693830d5c1ba86b3072d1b063c48ccb0d82275238cc3711c811b0666587190d8225bc35a84290c0631444e0834d0bc61e2c3db870b06320e64135827d0f2a25fc2318c8b0ea2026c29489b6999b17f46f84ccb80f21c62664c353062a0e52663c26f0416179404d822a9977082c05c825685d3051c1744cb58a821552647c7230561320e1ba86b307292aae1448df8952f02e42aec2570aba1182549c371191d288e35b869a8f57148434441ab841606aa38cc7890f561c64360819b144529361a98394944727fc414882b09e61ad42a08a550a4a178c3c587b70f721c2c3b186cb1446155c526846308f2292c04d87b294470d3429485271496293c04d85cb1916288c50883530d7d2a2e30184288ea31ad43a846e981721ba2383c7330e0e08a23d5c19b0f551c660cd89408dd71bac38c49598a4e17723c4c789152e32d45558959061a2a4c1788319062627ac6418a8a92b31e2454b8cbb07321ad455481a512b201e44f54cc386560c9c19481df04c61a7c1734cbf851e0bdc1584cbb8f122a5c1448958996b1e2454b835712b20dd43598289072d323e1408df89917082c137822a8f131e2470c47918a421e42644c321043a0ac23d9c40908491e2603c87888d831ecc1c18c890f05157e360855e99131ecc03c8e1883e70dbc0f94c8788f21282641c5250e092b6e31c8c268f671ecc54b835519062b6c5544c838f662a5c1ba8355034a27ac4ac82871c6131fe186839298d30a3c17b8aa68f67066c3d9819d147a01e44d44c678146027c00f4c6385220b12630c7370f71317632d878e8ef338ac34346cd85661b343bc4c59851e315e31e8aa698a314ac6284c558d12107e26b841e98a7102420f4c518a821ac42aa4c4b8bc2107a613c28f154f0d2c55346e986d614ec099865b031a0b5c39586e8983b16741e14c1788d21892608c6b10ab12d2629e80b903191ece51987b296470d5456dc2830dc12a9e15987230f6a1a1a519c35506ea393a4eac19f137d26f60e182c2933f121c263498f881211823f4c74f08951f0608b82c480b3016400f47bd88fa15623d9c19b0f660a1c4a047b383361e943d5c19f14a51e961aa86e08f27029c12047838f061e260d1819d13d51e0e51e819b152d1d7e2a18e128e630d5c35f45a186fa168238dc355050e1b82382c28f069618e43c381050bb738fc1594091848202442ed84108e030b2437cc33504791bd6198823c8ddb02540c346e186ea1ad41cb46dd8a3a18dc34346d98c6e38522d6ceed0b7216b2368c3750729153604d854c8d7f0a041b883968d4704bc16b462d851e1cca2eec53f0aa915361d785cb0a9a108a2e5c3470a36026c08681868b43032c78c458586320a241cc4583884a15340c3455d8e361dca2a6c7630dc114162df83d889af)))) (q (q (ReplayFast.packedGroup 6 0x22642c4822115b201c4338458997663bfc5c085b108aa02141258588913305fc0c0801f113226dc48448a786660ce4130896f02fe060401a81f1003e15dc453860b16c126de11084551701229e3ea807d114d25be0bf818107c2244401a81f1003e15dc3058b61110622c41108c6492232edc5c38bc5044211541258ac4915f22bc43248dd936e026c4b748af87ce0f3c03e8e4688370ce4199841a914718745ba43f7865a0ce4060823b037e143c28183a50ace15d41fb489184422eda060c865005606fc287833902fe0ccc2818181036239d4019844703e2007c41780c104c222444518e7716c1228e45788b3083211545c3489196d22d8c447c455049622ca060c865030205fc73a850f0a06111c0d88033003e20bc015817d01822dbc1f08e4710f301f4360486d9086066c43e40c1830205fc0d88033003e39d44368e4703f60cb4199817d07262f941c3886300f2066c060486d88320f8445187ee905f0e9c196833302fa2dc45f4841910da060c0cd819d173620bc46e8179072521960bf818110f22fd41d38865036200cc00f4865911e219243cc86502fe06044478e7517d605f443c488f96e600ac19c817f065a06040be823b031e088440ac06f10291bf60be86fd1095223611d85fa90f307fc03e8bff07ca1b02432ce47178e2dcc015833902fe0cb4199818104c22e2c12587d70faa007c019823b031e08844b3484f96e2114c5bc48298b6a1aba20dc26308351efe56b819f14e518a6314827104de25b23a9ce5b0bf11bc60cf89508c53259c139897c813b3a7404e45a78df6076a15ac58f05690aee04d896682c70ce4199818102fa036c73382ca8253184c5fd40498ba2380a015c02b17b2012433c8bd0818305f4408819d104d01260158bd9037e05f402482bb0c5202ee03f86c0809300ac5ec817f02fa01240a982df0de101260bf818117520aec05d83a50092007c0d98bc2817705fc281850d03022f4c05d8b97094a125c0b18839106a007a05dc17f0a06143408e80c1023501265d4802b17b2169c0df82bb0c522dac19c817f065a06041d28e75003e08ec5da80250cde2f8402480bb02c62e5c662867517bd02ee03e87c2809301240d7817d10521efc4478865012e04a409580ba8c530f7c1f883f317a62f5c2cc815c857700ac5ec81bf06720cb4281850d0cde2f8433a8bdf17c6165c314868d19e2193408c82bb094a08ec1df85fc8de319bc5f046c3839608ea1fec17f030215e475f415d886e0f0a015cb6b037e143c0bf8503030200ac0ae801f074a2f4c1fe8bd7088e10641d28bd30aea163c281850d17c617dc3468bdf0946125448843fd830205fc015815d003e0e945e983a717aa0f8c0be84030d810fde22385fa82bb2dac0d88bb5004a0cb419c823b0aee00ac0f881bf0b1e3ca42fd841302ba1004750415d87be06c45da83fd07ee2f4c5ea858d02ba1d2c75343b790f20674474415d83662f0c02685b102fe05f406c8ea500960f445d484af02ba0b3476541f182fe0604789402b806a2f4c01081bf0b1e0ce419681f10ba200cc018823b176a2e5c2fd858d092e104c1db87530d8608140158bd083e300d45e985030a1a00c45cb84a5092e07c40fb8bdd06720ccc5e1826301a22e14129806f130907c601a8bd3006200cc5b58bd71d4210645da8b97065a0cdc037820517a20b041538990837f07c45b581bf0062060c5cb41f1837e07c420b8b768ce310644b84417806210560c18ba0879f05f436041f1837e0cb419c82410a1e140c0f883cf044a00d4226841500e219c4378841712e11bc62018d268ce3089420e8970882b00c41e782250ce210740c184151a062e6a338c0350062060c5cc4499810a027220ac50f0a060eb41f1844d15b10f3e287832d0a060cdc01a8033006211345c1861916ea0f3c20a841700e608145008b6d05820c0c56644158b66100c70843cf96ca2d9c5b7832d0a060cdc2868b7b059212ac24c82ad159d07c619c81bf065a0904307850f0a062de41128035089a2fc420e806f12e103460c0817d01a106fe0bf8181037e0f3c0d88e750ce2007c20a81f1044a344a0f8c5030a1e113419c833316ee302c0f882631796093404d88ae83e307c43098c04882b0cb419c8241079e06040bf81b1003e159c0e8833302fa223442743cf837e0cb419c824102fe0ccc0c083cf082a2e0c44c86f104c606cc00f8891181e344e3078b78981f1074607489197062242378cb8302fe060468f86f1181609345e581b31122007a378cd1f030205f406d817f03022d840d9801f074a1bc2607c3a50c1e2fc25c1cb831a3a2dda20ac3cf037e0cb419c82410a1e05fc1998503030211341d2801f0366098c20d8b611a3e2e0c20a8b76970708841128bbc96c32d84127824b17992d8628785090a0614345c1824d1721106e0c0817d01b50f3e0df832d06720904287817f0666140c0c0817d17b62dac5ee8bb50836089c22683a5003e06cc1318bc31a3e094c06d8b84837f0cb419c82410a1e05fc281818102fa0f3c5ed8b6b0ce22ed4113841b089a0e9400f81b30ae2212c5e18ee3037e2f5437785b1009a03640ed824701b6225c05c8b8488372ed4113817f0302226420d841d17ae2f4c1d2801f0ad20ffc1e1467196d62f6c287817f0a0606040d88e75003e11345e983a7083a2f543f786711147) (q (ReplayFast.packedGroup 6 0x115c5bb803b07ea015420d406182fe06040d98061003d146e01c84630a06143c222845716ee146c19c832d030200bc073823d0165146e23185030a1e111422b8b77005e3ad21f0c5a71d3508c61188bdb08ae2ddc06f804f1c8d08c601c845716ee118c19c832d04d608f406e81ef8a1e140c0c080b1015600ec222403988ae2ddc231850f02fe140c0c0803907c239d42228eb501ba115c5bb81810072118c281850f02fe0f8473a8445016608c45ed81b1003e0e9c5fc81ef17960ce41998b8f04c2223a239c05117590f8602a8bf907c207bc5e5845716ee0ce4199804f171e115428d8bdb04c211cc5cf451b8072060411880e7015511ce19c8333016e1154125826100ca2bea1f0c3e100aa2fe41f4851a87c3115c5bb8039036205fc0c08e75003e0e9c5f783e117f1115e22b8b8f012a06040be804f1d8206fa22bc4630a1e140c04a844b02fe0604239845708aa302c5fc83a70b7601542c48e6917de106403b801f00fa1faa2c4c055006a229c1fa8569078511ce231850f0a06025422585090a1a162402a805117f22eb42e18bef0c2a131c239461580aa2fe40be80650d82316c309c3e91809170e20c83e1138601945a3458988c6143c2818095089605fc0c085c317de106448485888b87025419c817f065a06044538e751212090c04d88968b13243420b801e8183154c18c80c0883707c473443fd87fa2a6c0cd8a4087fb068c0ce89ee87df067c54c40c182fa03040be83ee87ef066c4b143db8a4a0d44344433781a2093e22b845517f505a6411819b10bd058e385874482530ccc28486ac81a3143c28485030a1a2e2c5c88453171103060d3819d12c500ce22c8b04805700ac03f807d00ee05fc0c0817d0066007c3e4819b0f8500ce015807f00fa05f43e3819b0f9900ae0df80c100560ce4196833302fa04a4019823b038e07142f681b103de07ec0f883fd0afa0e4c0b14033825206fc060802b02fe060406881b10b3600cc0f781d1003e07c419c833302fa37ec0b1c16301c611e41308e7716c222dc0cf885482c705f43e6819d0fc50346094802b01a2058c0b48221049e00c40c18b94849f05f4360802b044206fc0f88e6910ca0f947948bba82d305fc0c0817d102a05fc0c0817d0f9e253c3e9801f033601cc49b41638056104c0df80c102ba2edc2c483db004a0ce41998b8709321b5437b816917da07dc1308bc504960fda057c02d0b1a184c05740d182fa1b040b1841b018205f4360816301a22d8c0df815d00560cb4199806f03e239dc7348b79066e2dc4127820508b22db41c9838715e5058e0df80c102ba0ce4199861504ca098c0b185c28c2b06fc060815d06720ccc1ed8d0304c2170e0fb833688370304015832d066603445b1841b04962da40fa83930c51106e0bf818102fa1f5c4a887d50336007c039893887df1e244d9433796de2dd41f28b70825304a4060806f08f9093619b83f104990cde5f483eb17d909361f18bf6825305fc0c081290ace15a400f4129837e0ce40bf832d03020cdc00f8575025207fc4464129830205fc19b801f0aea06fc2fd818102fe0cdc00f83a703e206fc060815d00560ce41968333047607bc1f7812917d22f1420d826317e2034412685c3170d0fbe19c833307de0e9c5fb8bc906720ccc1318c0701a209345c685c388b222ca094c3a706720ccc2e1826301a22d8445483e50251170e0f8841b86720ccc1f7c3db04c239da19bc1bf06720cb40d88577111905762cc803507fe0572060c0c10366229c19b8b73037e106c2e8850f0a06111c19c817f065a06040f7823b07de007c2b385fa87df00c40c18b9c866f143c28180c10366229c223802b067205fc19683370302170c0fb81f503de08ec30a83a7003e00c4037807700e60b0446e861b07de16245cc8937020a25a230dcbed1776088433846158c3a2fb45dd8bf70832009c110858d1d360f84309ce4b1d4d170e060802b03ee228a20dc02b0836170c5ba861316f1170e01580c1083607bc44286150a1e00ac06085030366229c223841b065a0ce40f7823b110a170c0df861b00de213c4b945c3836605fc0c083a70b86007c03b8e68910b300c3098bfe909f213c44284190ce201c456c83e107de2fda442cbe908a62fc230dc17f0302007c2b385750bf518561108615177d16264488b6e883707dc060c5890182106a1fbc8af1a3d03062c48e470b1200ac060832d067208ec1fb861b10ca01f40d648658a1e1424281850d16e2088476e461b80de22122c4c3f7065a0ce4060823b10ca00ac0df833304c222642c48b610b5e20bc0128221115605a437986f70da639c44588aa50c3522c62cc8035114e1f3c03e83c3082612645c4803503e23b8a455cb8d04962f22417cbb304962e022c4c02b11320ccc19c826107ee0cb4060823b0b1215c4441822101362ee44558ee31d4116264328333067209841fb850f02fe140c0c088a7088e20bc2c4801e915f01bc4b348a782fe06041d28035003d2266199833904c20fdc432802b16e22da45b1824b074e05fc0c0858903e2007c734807d0fa916262878503006a111c03789811306119403b897e87ef2194015833902fe0ccc0c083f7115e09842c48b6916c6115412588b1130601bc00f458986660ce445782610a1e0fdc19680c104762194015850312de229c22389110832) (ReplayFast.packedGroup 6 0x20562a48e128fe3381c04686d48fd7192c16347e5860a0bec51c47d7829e065a35ec5610d791f5619d82150c151eb6536813313e91eae19a832b05851d76066801e8eab065c2e08158825b28e4595812d15291d2e2f18ade8e070a4c00f466386b2387471482950af9169e33185a68433102c20682188df30d941b18aee8def0dfc72c46db8aca158433346d7867638a410a857c8dab065c703805701a919c600a81588c3700fc7814615809e343a309ce950809184604682188bf73c0c01f80b48b8715241c086ae8b5318242be45a78cbe15f2078c21501e1168e1bc833a8b1b142c22245898bc21eaa2c3c60304a9146e3b2870c87c30f4c1f044cd868e322225cc37305690ba61bd82e888cf119c685447386b226f222bc0e50c21115601686d6835303ec0d44443808a1eb20f1c27703c50916026824485a3163c168444186ae320a20dc3731e31105e1a28e1a857319bc6ce419982fa0662077c2b901dd10561ab8a2287eb100462d43e986ea3a1c75486aa87c3152405a8f031c2616e433343d386e631820f1c37f0c12078c71e43378a861552183c35b022e191c16242db8d7202d216cc2710f4d0ad6143839684d30ddc183425b82820de417242379c0e1b020f8c3350652070c11e405984c60994043805883b70d6437c82c2837f0d1436e415d8bea0e6a07bc2db063a0b62077c0f702dd034602880f502e60562060c4ed09d6137c5a7406b8b2e1332030c05701b5012e0ce8b38806700cc01c804b00c60f7c20b802b03e206fc12d8e6900c22fd41f68be880c30f8c1f38bea809700cc0be88788067105c01c817f0302012c01581bf1d6a110401981b3003e0e9c0fb83e88067012c015817d1d66012c0158417007208dc01983df1d6a110419b8181067205fc199826100c220bc3ea87d7003d018601983df0072105c025802b037e08dc75a841308820604055821b066e03041e983fb07c22fb2025c06b006700e419c850906661434019802b00aa014c027805104c2131c025806101de2f645ea8ba901a21b6a077c03300560ccc0298339009e0984030804b00aa14242868051098e00e40be88ab01a203bc033858681df2e9c1258b7e81a309340ae83f304d1018602a85090a1a0144263897f130e019c26e8938809700cc01580550a12143402884c700720ad403081ff0095018619980530672013c130805517aa2f0c1fa81da809700ac02a804f0666014c19c826116c203bc4bf898713060f2c4324033882e00e4284850d037e08dc12d806103e20154029804f00a2131c01180c1049a16cc2da80d1009600ca060c1810156086c75a8413007208dc19b83d30829018601c841704b608dc0df85090a06106c221808107d20e9c03080c1040d0fa675a8039030202ac10d8413046e093419b83e917762fb41e9c58d07a5110e20b8eb50072060405585ed046e06fc02a8053009e093422180d1066d106e01c84171d6a060405585f30b9d105e001802f005508de0c08237015510565f48beb178a1d545c343e9830202b420980ab04360f842c083d313710f8630e8bea87a700b41f04337976a2f4c01683e884d309a45eb40ef86720cb44b381ff04750346068850f0a12140c2868bcd17e2300c5fd80ef172103465b083390666098c06841bf81d206fa129c02d0b1a3a6a0edcbd5009a2f740be804f00a22e140ed8ba908b2094c3818a830eba019c1e9812d142903460be80d713060cdc068845917e90fd62d485b117990fa601c8181015a02ac209821b046e2ed42c683e19d4e392c74d43cf8a120ccc76843b5821a041c49d41db8b5604840ed8253170909a65e3824b1715093e0ce819f11d908c643181a710f906fe21e8eb48067142419c833304d214342638b7f174e2eac5d78bb10966094c01941398b1e17ea025c509024e14342678333067209845eb8b8517aa2f0c5ee8be1049e094c25c8b04807f16e43054039807e00e460083f917f2100c60285a507be05fc0be81390e963a94025866f175a303433c805117ce0b7c0bb8152827300fc01c8c01080630141188bef079e2ef42c6802d07be05fc1da8139091e2e84018811d02f206fa1e7c03f007230041e7840318090f3e0fd81be846300fc01c83ff180106fe33c8be6807f00fc0df804f171d06fe01f8473007e06fc0c5806702fa059c49a41bf80c600fe1f08b77082e06fc723803f17de06fc1188c0502fe06041e783e517f20e9c68183f5003d00fe0df8231180a05fc0c083a5007e007c1f483f51a062fe41f587e487eb2e3c0d98bcb06720ccc605826904a61f521f4c1bf1c8d00fe1f08b77007e10520dfc3e1037e00e40758c0087c300e460080e9005e08c4602803918020fd45fc8d031816168c1d383e917de16040bf818103e202ac030801f0596086c5e581b1171e2ef40228253005a0f821fac231180a05f4360803918020f945f783e9805e10e475a42318072300419c832d030207fc101802b047a03a40f7c02f015500e60bf818108ae2ddc1188b8f0a360e9401d83f517f2115401c81ef07d2007c47b82030c250fa601c83e9040630121f4c051175a014c5e5803904622e3c1fa8bf908aa0fa4660820117cd07be28d81ef00d6229a0f7c231171e0fd45fc845508ae2ddc01c80e70fe100e6231845716ee00e419c832d02fa08f40f7887907ea0f9c5fc43f58a36))) (q (q (ReplayFast.packedGroup 6 0xf8c1f883ed1b7932361d28c8d07c60fac6d94c8d874e0e946d383f11b9932260ce87cc99070e941d5875898f30e9c1d28c791b420fcc6cf4c7987d60f9c6d446fb84461bea436c81110d931de2a2851098eb14ac2fb4c658ade15e40a189bc98b70df470343a987520eac2a785510a21315e1ef8c478ade159c2e7441f8a4a107c1ed4c31850a070c11f4c1d86a216225f4c3a507562fa2607c5411c4522c60bb88b08f83191c3e04c0d869e178c28b86888833165c3468ec6815f10640574c0b894a3074253424f8ce6372a0c5c24f07ce0fcc668818b18ed093e127818b18f20fac63a424f99a60fac6674231849e08c234cc52b0d311b163628554980f029c0764c05901617843f743f7977e0fdc4a54c03975a252c0d189b297e33bac5f84c018f12258c0ce89b297ff2ec46948bfb8336068c5504041826211d402046fb8b62110c37d82528d330d5c34c4bf9823a332409147d58bca178c4e5475b8eb612aa37fc54306e6065a369c3591c3a1f5224cc44309321b4c37f4bf7854e0aa465c4bf5809e02023bec77d09752fc62d88e3697df0aa46d74bed8b42182a5f5c5290aa92fa629384a297cf142c28084a2892b376c24a8daa97c32f846f84be58a5a128a5f1c18f1bc60aa46c740eb81d60e625f0c4951b712f761ab86968faf0dcc3eb46998d6e1a625edc5271c092f6668b8c8d0bed2f5e1ab86b7072d1f06148830b0f8107ce141835503e52f561be85490c2e065c09d80ce97a70bcc1c44bd18bde190c34e453b86d614ea5e6c527066d12e61aa84b884c70ce401985df065a090202cc26300b11e0e1a287829023067c0d2881083b716440ed4bb3834e2eca01dc59300752f2e2858501094d2f26197832705852f1e0d88bc6928313a4275894083af05f40eb403b80760f125e3c1b504792f162ef80329787088c1108c46977f067c0d2893492df0d644b74bbd86b6190434e4bbb8a6211125dcc0a5003d2ede28b851513952ed62e1838118be065a36bc3590dad2ece0cf885e87df069c1f7470186b21c025d8c19f034e06944f4429986f6197c14c4a6789d613642708a6685bb0a4416e4baf82e6065a5d6c1a7034a24fa3c4c1a70f111c0e714870306752eae2b685610c9523de0d881b70af615a447b4ba789d613845214ba185f624f2338c2fd1339003600686708a7714ec099818c90fb11bc43e42b586ea0d5415a4b9f94f6066c5044b5d8a5e18fc34c46bb8c722d72096c6350d7504ae095812c970b182c7434a4d86ea29325b5cb6b170a2c7a5b5c63916d52e76186831305352e2602b81548f5b03ec19d412b82561eb2170c2df063503ee17080fa96e72dcc5c48b14826f001409b4b9b800a000c06942339c4608ca5ccc0cf007d2e4618c844081f703ec318c631053522a618c88a8949b0c4c5264b8f8f5e1e2a3ebc5470fad2e362a38ee496d718dc58d421f868e087c154829f16d518ae2f1862a97130e0c5c44b8b867e0aca572c3450d111a2e2ed868a8c5718e4315468b86961a2a35dc10105650a9638486bb054a08a23a5c74b16ae1794572474b8bc21d2a0aec35d02b92e265b9830514592e1e1ae833a84b7077c188825a911b08ec2e8859b0bed00561c0817d1c52223434d400f802a003c06a488d8bd62232219c52d0a2210cc2554b858c762d7a316c3690c592e0e3328ee496df2e0c5b78b1497070c0417b8b2085330a641734aa7851e0ac231ec27703be0ddc71e41098c7a14740848aa697030bd4157436f86de31fa5bfc34b0b110c860d881b3040d0956190828d04a92dee0e280a9047d2de601780ac96ef0dcc7184b7586aa31fa192cc8f064912061ef848096e70c041818a4691330dec44c4b718c0a11825b7c2fb1625097e12e828a811b097c04647539aa21d4c6a6425585ce074c12a4b6d816a3c0c6fa803e96d71cec3dd862a8ea7165c3a94b69852e0cea5b3c595047d2d96292810d18ad2d8e2b0864c96c316443264b5d8a4a2a9a2d4c31508810b1630385a884570d04115403d858a00f416148af86b6191c297869c825f22bc0974b47968e13b42738b4c968f29a42718a528f2f1e5c04048af8fca22ba097c7e5164104ae097812b15792c162b9856b0ccd2bee24383b91cad2bce2cb85f884c706d40d9826295bf3b3c3154ad98a8a1aba567cd4d19d6089c6184acd890e14b41dc84a2958b15ac2fc414d829a052400f4aa58a5a39ca09bc00301a9023604681369507139c5ae46a38c2a02022d1c65b0d45161e0e985868abf1ebc36e41d78522168a0eac1d703aa157a511c60509e126f633385c293730a4417449b78a92388a414c5b3105125fe1088277047925be19a82b70479223678180b50a9216e444649118016007408e464586b219142f8869685cb0a44172461580a21852486c7bb0d1524260cb80571c0d23de32582c291bb0cd411d48b3805e0202458c05102b122be17e8a4683b707340ed48ab850637ea454c283073107ae1b98dfa80a7081c02981ea911f0dfc44748a39a1229b244cc6650d5d1fc61488379067615243f84897828605ea448c117058d223e30486070cc522367118124910b0cc4121487d8b92189a432c4ff0a161132431c1b70e05215610a833a827f04fc777475d8bc6082c11440bd870202dc05e429382fe0a4c70e40cf819e1d72427c72f0f7520be70380870da9) (ReplayFast.packedGroup 6 0x9940248260913f11a420f488f82660bdc32d836b1c2d21b608b8bda90c7150c167484984da1e9a421c37104fa37ea41ec1250d5520e605c8c7c8917122c0a584c88ef3198432e857c846308443bc827b04c23834118823a80eb150435a83750d5501a62a0852b0d560494356403780ea01a400f400b810e00dc00541258b721a6c2e8812490570e042e048278a7e3bc2167c52908f2155a005c00b059d20860058bd48faf002c3eb46d780161b5a40ec00b1779204600588629017002c5cc470380161c0a402c00b16b90536005814c827f002c09f40cf8016033a3ffc00b111d198e00586628b4f002c2d3405980160162024c00b00910fa600583e8829f002c0a7411580160452320c00b0c811fe60058c668fcf002c758463f801618fa279c00b09e5049600581248afb002c2be401f8016007a3edcaed13511f3601a83c08f8f141426347bf80262e7a3d9c0e91165128e24384a287df002c120823d010e399200cc0190f7e067453d42c599fe063a14cc00b01422ee2118c00b0b360122068c00b05320b12025c3ef00962aba00cc19f034e29ca009c19f034a2782005c0d10026006400582308ef3084413d82648d53151c1d341398a821aa2068c01901a204e2329c545133d034600981a7034a209a009c01300fa03422b7c351030d0eae2a4857480270eac09c856f075604e400580128af30dc413c8e3c8aeb1acc743456f834a1f1a299c1a90675002e00585c30a92194a227c2270442359a1d5c00b08510e9e0658c5a874b1acc2c2424d973a0cea00ec6b302b9002e00c813901a2002c00e807b1021007600580190272004e0cf87cc8017002c068807f0025002e06880190aea15bc005860b0fea11fa005c3a7074a101403f8203040a01f43ed8381003204e400e800b0af20e945d684411bf614cc08d8b610951034612686c1003203443bc87e68027006409c83a70756113c2a284c50f66004c29687da8027006409c83a7003a004c1d5844f098e19940a947f58196185a3f7c3450b111f8e1e5845a8ca7384c32947db82fa26da3d9c4eb09c220e23d0c37b0a92065c78182df0731168e1ba833a889f13ac26c883c879f11a4204844e82730f3c09c88ec879f168c1e788050ef315d42b785490702185c70981970196182c63245a3870608c22b3c60508610f3e0d1884285670bec1c4423988d21eca09cc56f0aea159c17887a1116e1de44668349027208e41e78319061a210c46a828f06d20acc38f87230e4e1ed42d18e2f125624cc3598545170908e600e800b04711f4e1108186879f0e941d586350c7218ec49983cf1245159e3ed856712661acc1cc45678ef2159c2bc86830c9a233431c87a1116e15d43e983730fb60e4c1aa889f0bf209bc2f18d6c8fb70a2440247d3900a01e443647a18ef223341a481390aea159c00585790f421acc32689330c7238bc29287b90d96061c40282810fa63a1444f81d10bf2178c6b682211a711e863d083990fa70c644368617019620123d0c28110091de640284ad851212b209cc1391086041440288cd108621b40d188ed03d70a240f547718c16170a329c56f0af2172e33384ab8702318224ac5490a2112062c485e10f6e1d8c21143cf8a5e12aa1c8c3450ef104e6126807f1205034641581a51205006600c80d10ade159c069c07d0b9d006600c86b10902034c23a801901a214ac2ba84950666142419683910d3604e435583cf04ee00fa24ac52b181d120660880188723004c0058eb50055006606885750ade159c00585790032150424085530c9e14a42e7864b0bee01f4101820503fe01fc056823f12220b1c4058c0507211206068856f0ace2074240847b0b9d12060688459880611f221dc2791c910ea63b887a087230f6c3dc86cb0fde1fe43e985cb0fb5034e62380d1849a0e443f3839101a615d42b383a7074a101423a8c510bee118c3f187ef10161fd4602852108120d142c480390f6e1d8c2128541075232240d1818307021f1c65b819718c21d7c0684391874e0e941c8839588f610121c8cc51049a241c360817d0aea15bc2b38579074a303c5f685270a5223ec05a88fd0c9623d42fb84690752178424a40d38722159c00e800b0af21ad42ac83991042034c20d854306e603942aa83950a56149c21d835506a62fe4329880b0ace002c0e887ff074a2f8469e8d9b17ee231a069c6b50ab2225421d852b10420e441cc826b08c609341d380130032120423d80d30fde202c3fa884906a2374c3cf84591901225635a8cb49093177c20a8c0490431ad42ac881d849a20723ffc5e10bc622521c8c24d0aea159c1d38579074a1ffc20285590d6e0e4448386c11d72149c29488fd0c9623d42fb86370bc2376c6b6861d1bc91ffe10087fe89031f9c0728480903b11d423c87e68fff0bc42b383a7003a004c1d58c5708f60c64189830d0ffe22c40a9853f06e613145eb8ec717d2207427387f8903b2074410884910720a3c5b247ff99061ffc62885670af219345f487c709aa1fe2641c3a7075631e629f84c698af0c64126882b003a002c189811b1906139c47e448188361b02126c3df0ade159c2e783a518ae12041d3824d07523232240c48109d213b4421448180f2120263ac545098d06261b981888903120462b443b8aea159c21d8c749867358467782271865315e1d38c5718f2)) (q (ReplayFast.packedGroup 6 0x41c181b30566062c684850e8567054c1ac82a30a1d06ce0d9816b02a6000415682c306c20d8c0d1850f071a054440f42ad8ad2002400d857b0c9a046c5ed821d08ad06ce0a9838311f621120b5c15300020e0c2b885690af606dc0d1850f108a1f0c0be8d090d520c6c40f88170c2e0e041b186d702d602dc418861905fd054e0ce8001095621fc29281b306c20dec1bf885b10a209c417d83910c6a18dc0a9886d10e506ce00084ab088a067443f85770ae215a400881b3055a118c23d847910de39a42e786c10bee21a420485c90bc2107c1f18dc8855b21fc2bb85710ad215ec0db8ed71db2140c29488730c961b5c2fb88690c6e215c47a85e1021a32ca0d9c87f06860e0c2bb8569036a06dc42585f904e61e2c2f187bb00721d1c19d835f055a051c0d942ad855a0acc42d40018dda06742ff84150a8215dc2b485f90d1615c42bd875f0cce0b943ee87cf0ff6196c2f180008ddb06742a086ed0d1721dc345864f09a621ca376c5ff082a15c42bd82a307021d7c77a83590cce049c17287dd0ff624443ec865b1c2a213c3c7468b833a111443b847b09b61b022ffc4150a1e0a8c0d185ff0602206c1ac8813070e0e1430b87c3016e032c40b88310c33082c30287b10f1517fe0d1883b0a1e0e042a085770ae2004400d838d0c2e1f0c0ac80cb05ca205c41882df09a620d45f682710c0a353c072864e8a1f068c0ce880c8a1b09ac11d445784963292222c19d0f9110562b8857b03460674422887f100e1d7c33382e48803115c2ac42c38a4a0d0c0da81b703620d6416182c10c6a040434383910f7209ac36586ed04750e360d1819d101a150c0cb43678aee005c2938487190e3b62172c5770ae216843b841b3836606dc0d8830b05ca0c9c160811711ed0bfe0d1881285f310f40d3883e82130a3c08442a382fa0a8a156c36706c6216a0c2c1b3036a0df40c242a3870238a2125c24b11fa20d2125c107020a231211bc7df04e61f3a0c5c2f91176234417f881e82d705ac4418273114905ae1378271111505861058e2480570dd401541538c72215a059c47b0c9d00ae0b5835700560c4c1c9402b82d6002400b8011036a06dc1ab833b005602cc28180330bbe1a74495850f0ae215a42bd865102a6384423b83b91775054e0b58009002e00440da81b706ae0cec01580b30066177c20a892b02fa054c425819f1135054e01983570726140c2ef869d0ad215ec32880110056143c284857101ba03a430c8bbb077208dc7348319036200cc0be801100360c340a98161031620320b5c5690af605ac156824b05460d4c1c684010c9a186422288c719720414467444591aa08742f185ff0a4e066c403887f0836150c071855688030c6415642a384960ab40b585df0ad200240da80110af606dc00b833b0a1a140c287802b125602cc07484450626186432682a300f630941e242a3836215a42bd864d0c3200440be801b05460c340a988d502c310041118b9502c22e92200cb9702c22ea2125c2ad036a06dc125831506a61bf419d424b855a05ac2b481b3001206d4008857b036e100419d802b1256193406e82611a3e23b45ef8bcf04962e4a30cc009003605e408d4401871a15a42bd864d11da35c430c82051bd50ab60b585df0ae215a400480170802228419085e1055a224a2ffc1a5125d10060b585e30642177c2b885690012005c2f28915055b173c03e8401080602ac0b242a7854e089c1128cf8854f30a41118c368547006c004811b03622f7c5d18bc10446233210ec8b70c7222c20c2c0cb04c105ae0198e2906a60cf40b5838d054e0bc42bb85710ad2002400d807900fa0c347578185110e206c45f819b034a215c464841b10c6230c06e80e30bfe2304232809b17da37da0c2c5690af619340198e29067a15dc0d882a3030a0ab446a821d020a17fc64842ad836234fa151c8a1119a2224292828f0c721a2a0c2c5770ad2002400b818511aa0ab464d8221043a17fc0598c18843b066c0d2892310c618e443f41858ad215ec32680331c520cf42bb81850bf235b20c2c5690af619340d981b5043a088462780dd04c232e41518105108a207c40b81850cfa0da439d890c854f15a4004801b0af606c400b80ab0fb21f3c18c8eaf0f86193448881051836324c1108c9882d7002400b816b0156201c1ed87b90d9614943e787d90aee15a42bd81b1064217e45b082ab12220a9a155cd071a9a088461d416b8aee15a4004801b0af606c40b5832100f217e45b0811b1b2e341c6a68ca1119a0ab4110881b1876066c0d280dd10ae106c464416b82d60c82153cd6d1a720a9c3e9416b8aee15a42bd85f916c201e4004801b023624cc0d8816b10360a9c1558d38926706c44998171103524ce6508cb305523242495c0090022005c055802a924b06d40db8355178e2f1419d4923919218e44974911900e18e43ec49078bea0d745e3490386e60d5c71443b797660eda47ec10d103510f60d281a311d10c7e21e823a84571edc3dd870b0e8e08ac18f838891f7068c47747e98a521fa247ac0090036149c09148bd8fea182c05a48398c0a20e217cc2f905ea0bcc41142f990360be445e48cf8bc6233a476c8870c72228246ac81b0c722112466c887020a204a463c5e3108922de467863b124922c631b88c48fab11a44c742658faa25c42f0897a8093) (ReplayFast.packedGroup 6 0x3b62211c1bf017a23cc3608543076f14a4362855281a7034c00883bf09490c8e05385f518610b2e26385bf059502f60ce8413037e02f41db8422817b104c191850f0fe613cc05e8808864716846288322887f11a422d43238346148c1d1839f074210fc30b84f3016e22e4423891d06ca09c430284ab08be24b43b585390e6a0c8c2ae443f837e11bc21f44f3873a0e8418e443f88d223e2211cc5111010cce199832d00d10fa62ef8c30876f0e741d0886710d611bc18e436784e20d1423484f2837f15041f4847b076e0d9c1ce83a3074230443278423110221d428e81bf0c6e1ed43db8435087e1d8c435849b0bc2060c213442387d211ec2a08c110c2e02dc1f483a708f6193c21a807b084513ce302879e88470edc211839f074213cc0df84e70f5e206441688330ed21814234845e89e70e741d0890f122e178444f44238346211a1f4c55f07d211d423183b7073a0e843f987ed017a20241a2852109e502f61ce839f074214ac3588015016a1f44301809b0bca108c3b08769017a117a2afc3670f9513ce2f08c5485d30a4418582e887d30d9c3e585430c9e1fdc27384d30f8a12ac3fe43b7876e0fa419b855f10120e741d084f308c611d418e87ec8abf11ec279cebb076d0fa61db83670f9611ec75d43b78fc20edc03d8824876f1f8423d836710c2150c32784e711c90cde35b852b066d000613d800086cf31441f4819d06ce150421a4367876e11ec1b385590a821ad432788e506a213ca1b3c47b06ce15621dbc55f076e143e3f984690fd90ede28783b711b5157e29e87f28a1f19f41ce83a30742148439c8761189513ce33e83a307421474227c7390abd10d62948e5c87df199426543e9833a23c435a855908f620221dbc5250cfa0e8c1d087850d921fcc1cf83a11516116a1c5c6b512b10d9e29e86b511c10c762f0841e85f30bec17e82f714410bce5e1844e84d309dc13442e58a8605340cb42b386ea0d5c29882b283cf0dfc13d8e3c800300040f34231800208c2159c00105650b0e00082c285bb000417942c780020be2005c001001500de0008036854700043bc412580020492034c00100d10a6600083ee8467000414c40d18002034210ec001104106de00087d6836b000440e41b18002202a0c2c0010465053e0008804829b00040a6413f800204fa067c001019d047600085a6822b00041f440e18002229a06fc001029d034e0008114815b0004320409d80021fe2015c0010c7d007e00084f2803700042be40118002007a004c9ab033a256a000c001001200443ef401797922ebc1634009801206dc008c01700560d540da4009802e0474000817d0022006c069854300f2208c04e8ef702b20d9c27388e280030e0c00480ad0002034e03c821c815b00241c180ad00120e0c0db800907060a8c1ad85490702005c0c285770ae215ec069860b0636172c35740ad836e027600b85491dee384c10e82e505be034a042c0e10c2d005e04e8289013a15dc2b885690022005c04288df015a217c06f88ef050a09fc44585f90c16229406d85e31071037e62883b7015b021446f809d0aee15c40d882a30c2e02b43fa80e501be182c452860505ba23a4236818f18920a1444582270d721a4c6ec42dd810a027405686b111de15dc3fa88df114a181430b80df01ca02dc1358569050a222c2fc84f108d21fa446c41418bc605a2042c08518a20002042c085076e02742bb85710af63bdc3fa84ab0282182c4de416988da145c2184085813a087400086b1015a05a2012c0850049092e1ac82dc82a70dfc0a941b386020d1420b8435063a176a04ec24b00121f7c1c5809c801300240d9424b8012092c287838f013b002440385770ad20a0c2fc87cf0bc600e404e450f8a1e0d4c368450f8012201c2bb8569050617e43e785e30ad215ec32689111be1128e180839089170df45c34489838e25fa035c1cb1021001e346806a8007001c0018158846305fc3fc826283cf0ddc108826103ce0d7411887f902fe2da2118c35d06ee08441318e7d046111162a28444889f113c61a44578a9220aa222c14717050c861378320887b151c24544158a4e128a1c6c35b0f810a962988bd081e317b4078421f868e0a920eac227043d06be0d781d486c324243aa4255863a09521afc3470c550c861a7875c85ff15245da41db8b1e076a00ac35d00290be62a287790d550bce2a282c386ae0dd4159c6b3107a15d2156c489094901a6358806884bf0d742fa8792836700040d9424b849620040d387de849700043ef42378a5233920dbc07902d104761b9811c836b2f1c2ef8033013b06d40db85a2804b009404e8e9a82d3143c0b4421d85f210f441140d38ae215a40698320823b249401540ad8aee15c445e4009823a02b43ef844505460d741ad80090d6206ce0d388008013002400b80ab0c2e1f7c00d80b504be30e40c181a7193620045e68122823b04743e48c51033e20020c5c2f3051e2e2a0b5c2770475054e2a086ac815b002400b826b02a608dc48380ac82a706d40d8826b02a608dc1ae823a82a706d40d88357047600aa08ec17d120500060a9800102d6062c08e853f0346143c3e1817d06cd04762b48009003615ec0d8811d0fd5062e0d9816b02a600041c185690012006c2bd864d02360d7c1568bdb031608741258ba31c520de428741b382a6))))) (q (q (q (ReplayFast.packedGroup 6 0x6944a4819f12c20d545bb438d89ae119a190c01f136101a61ae8068862b16e401f86d305222c12171c1d3130e152470989a5030a277417d834505b21d043a28dff0f3a16244e383b7139e0b0e2e4846b0c4906162a48e130702242430b817d0a5601a43588ed31e06074c2dc8b050db60354047818483a701cc10e41bf98a2276a099c52d04660efc3ba405b8b7e016a08ac2a30b4d02f62a280bc81ef1514243852f0d2a1a6c32180bd864e0cb41638d150d5902b605e80ad033e18ac07b80ad033e069c05e886106ea1f2c0d2880f0a320e8c1d0878509f61cdc38587b9022a22041a88e2f1c2a1b7442c863510ea0c545498df91122214c14381b90642213208ac0f7015a067c0d380bd10c20dd43e581a5101e1acc1ab8cc90e620e5c171885910a60a1c42e8349051e21341b4820b0e7503de056819f034e02f443087cb034a203c33e83a5110102f605681a5034e14641d183a10a92185c05b80bd104a20cc29b80f70ed61cd433e88470aee176a05ec0ad034e12ac05e84d911cd02f62558617016e1524056851907460e8405e89190a6e03dc3b587350cfa24b42bb85fe81ef02b423685a2817b1364056405b9ca60f7402d8d0e815b02f407b8921015a134c49440f7817a1904498852f015a24a448d853901ee23ac1ab82c30d66152468d887b1196045446982e30336210208ac3a3073e196c099872d111d03de05e891b0c8224c408a81d311a602f405689290cb603dc0ce887b0a920e340df873e871b0d0c05e82d9116a1a1c70341bf817a02b4494853907460e7c3b781bf0975074e05e81a3108220543644115817a0c0417d83051196234c1c6884081ef02f41c086c881cf0dec32f86ae815b02f43208931015a039c35988eb01ee170c36440f7817a190449880e70d6623ac0ce887b0d4a1bb2073c0bd015a1514355837511d63c0c36440ad817a199446980e7015a232c32089310a8a1084490857711d61b141cd40ad81ce13042a280bd0c8224c407b80ad124214bc4578d170d8a0a8c43d85d302fa144207bc0bd0c8224c41ad865d0cc215141a1834d11d6227416e83750d66140c32281150dae1a5c4b78287100502b605e864112620d6c07384c30cc203dc0e982a3015a0e7434b86b3084d074e07380bd0a8a190449881d309350e6e43d81430da1074e3b980e7017a1904498839f0742180c34f85d10736246c489846909ce116c420853d03a503de05e864112620d6c07381270cca234c32b872f01ee146c353869f024a181c2ec8503116a0cec4018369051a0b5c17d82fd11d61614420451b81ce02f42a286411262126e2ba842791d6068c420819d03a7050c43d40f78e5e1d1c05e864112620d6c07384c3024e199446986610cae0a8c056839d0d2e1a7c35988eb0b960d8c16c80f719ba22d440181d303ce22721cec39d073e16642c78da30cea3682073c0bd0cca234c32e86610c8224c41ce83a10eaa248428f875d0d3e039c151842111960d6c32280ad024a227434b8531069a177c489809b1006109c3b3870f19161bf445a873111d5108628f8349051e18ec17b810d0d9a126a073c69f017a248428f86411262158c2e880e70ca22f7438040e7817a200c30388b5123617642e886a70c8224c41ce83a106b6049434b839b0a06244c19d846901ce22741a6809b0bca108428d8c8a81cf0adc12180e712dd1d7605e85450c8224c42ba87008dfb02f437e4755817a190449885450aee1c0647586fd9dee1b260ce887a8d8b02f42a28641126215dc36246878196200a320c0bd0c8223ac36483810d0e24a4376cc610da3068c4204687817a246c34386c9817a21ec05e86410d8b0674475468b8c0a0db465d4641817a1904494868b09be2102343c539037e1a1a345c0bd0c8224a440180bd09b601ec48046878a4a0e841d1867d0e721ebc1a8868b0cd61a1a345c5250cfa0e8c1cf83a10ef9190605e86411235126e1ce83a3021a126a320c54506ea02f43208841033621ec4018909074e342477b88b511a6052c17e8525017a1a2c38288ca8d17185c0618011016e02f41cf83a10c0a1a2c3d7876908be11ac03889008d170d4429280bd0dba3854344878b124218d42ef889d02320a1c0e587008c830dd4292867d017a0e8c1d083d310f614f440187390f5e1e1c55588ca8c7f04141818e20824b1a7c0924447877211dc5f384468bb713ac2ed462b8a6e21c22ffc4d909c2247a2fcc087009e00bc00845db89c220da2e5c0bd05e20bec180830511a6232c4dc88408b4f037c5c645a3873e0e8429b845c8afb031c06180108af704fc77b45778a5e0b0a1d4c549056506fe0938ef6817b02f41d481bf0aee138c47f457789a602f22b8c6b509e7118c2ac40bd817a06fc27988d70752136c47344f389e615a6293889489e7007c49386b50a8215542ac852908c613cc487455f88f23ae2287c40b00350ea61d480bd037e143c46b88db08de314427988f08a1f0ea40df801f0d6a25642ac84630a1e13cc47984e3121d143e49384e31209108e29586b70aa90ea629f85290aaa154c23c80bd0d6a1f8205ec50f017a1fb42878423017a067443586170b4202dc48588ad073e0e842e4846b0c0a18941d4845e8a1f1504211852909b6154c23c850f0ffa12ac0ce87ca8a1f108c27687c485ff20a42e741ad8c2e06b417f44c788f2) (q (ReplayFast.packedGroup 6 0xb2216ec2db0d72186a089c119022605342be8d0e832f0dec364416b838605aa085c1a5032e042c22a86a9128507b62978d1701ed065e0cb81a503da2514085834f175a151c1be8e0704ba0b744a6434f815224da16ec38d0f2109761d5825d138107b60cb8547074e042a0cbcbb1033e069449a819f034a042c2a5819705ba27da0cbc19f034a065c4f085e5181a026c3db876308ce13aa0cbc10b032e067c0d2810b13de0a044fb85e107b61edc3b18467012a07b216ec3570d661afc1fb41ed9d0a0d54108851b087611242fb81ed0ba215e20cbc6b3032d0b1e2f08ae284cb03140648010832f0dfc2a28cdf0c0e0b1c355865d0c120d741d08488821719040cb85e7021602a40c489810cc20b744e5834f04ca09bc213856713851b3631c8c688c93181413781408bcf065c320864908a915d6500851586d2186222ac1a5033e27b20cbc64108aa02a42a583f70312065a126c1a51271065e05481a5126e14544a6418986ea15140cb814b031205f41ab86b3088215d4355808d0cba093228ac515069e179c34487b70ec6026c2338944871b17841c644558c821154324c18906ea15140cb814b090301bc2be445588aa11c60d28ea288ab190435681a50c820dd4324819f13ce27dc1b4867d06a211c460e87af0f6a1c8c1448dfb13ca0a3c17b863905622d9435d87330306082c24084e908a9192628a83750a9617b4301819f13ee0d4423885e1086219241358b750f7d1b261aa828718fd1b16137820b06da10243028a96871b026c1c640db8426036a356c28913810b7628982dd176d13ae27589ee8b4713a427589ea898b13cc68184c48acb070c04e8c310b461592353c5e10bca282a352c5e10bca29f2350c2891bf51a6e27584e91421073e04e83a1048208fc10a87e7039e006a34bc4eb09d2138452742b58d660ad2343c39701ca0622311c4690c45111e29684468c7f0d2431f42e586f20b92134c21104d11866137861883ab19f40ea422b868208aa330c0a912e117662f08ae4856f084c10a8410802b3c0c32e8661016a0e040be835d099200541d086970bfe14bc2ec813510aa0adc12146238c0a188a264c0a3013e1322311c5e50c4519c606f81968cbf0d0442446598c7218dc5144641834e1902324c34f04de1e7a320c1a50c81188e13786228c832eb45d886171dee030c06f84e900e228f2315c5b709890f1e01a83c68c430a0c1aa836e8bff00fc66c44a18d2217ac25045f38c762aea1f7c14707dd13f62c78b66846b13f411a45ed8a8a22622edc86517c9015624384a500aa02022e5c2130125129601a8031094901560288055133d171e120851b0bed10e621c823e8b47165c224459b8ac21a822c6c86509891126224823e8acb070c3d58e268a3709042cd823a861313fc2c642e785220c2417340f18d3e03c227dc649028913ce24384c500be3b92264c0df1ded12ee2db84ca894714c40da40f181e20a8a24dc4870597185c0a1854705963b52245c21109150ed61da8947020a2652213c46d08e2270a17cc2111e110a5e5d0893e84f30c1433842518ac215942b1829b1d3109262eb820f811e1042106c20f05f20832107c2f9060a0c0450f420d94620c0c588408389fe020a0e2c4e109d6251a0d0c5f30bda006a0b5c21102d505161de8be4827b051409e4199852e2e1a067c54706fa381c0cb814b019d02a6054854b180228cc1fb413d827a0042085c9430342256a084c2f50211040e28284c88153151c081837d033231847038197019a052c06f854b180606944a2827906aa08444218299038a24ec2ef823b012a02a44a184670ec61edc71789c11299040e6848547084e0f4c1aa818906e60a0c48481971bf60e4c093814b05e20a0c1aa81a5127624f449c89c1129a0a3c35d8103021619f41b483491c5e1ebc3db87270e661e7416b82d50412083410782510492196414c80ad0bbe171c310445b8a0a3b92213c4ab175910865338a8314d9101e358815c87c3181476643a58c5e03f424643a18be217ac00d439f8c0a1f521cec5290a9e1442190c35505062dda10fc529112906be17d82d8815b02b40d741d19bfe19f410f8eaa837f14dc5304141869e05020c2c40708c105a60df8169064225240c289db03a20e72190c169034a068c19089da83a310840d28949037e185c0b481d105c6074c14542e3870205f41ab83ab0d660f840468f151e0505a60df816913620b8c1ce8169884206fc0b489b1034e0b8e4ed82e3073d0e6e31c84a282d325dc4ee83a112ee27740df81d113b6185c0b4838f073620544d28719130e02dc0e8826b06d218644e7439b93b606944a44169837e27744bb834f0bc6074413580b50c0605a44e741bf873606fc0cf8960873725841cd83a508430a0c0e843a592c20e6c4ee897712c2067c4ed83a188521ad430181d104d613cc3ca439b833a26c20e8c3a103a226c41cd819d05c625821d1c78b1bfa33721d0c1d113620e7e0d1894883a30e6c35a839906320e6c3708353132e1ad41cc87a512ee007c4ee842900ea16e41ba85411292066c08289610c72106c37f89091cfe0b7c36d800302ea390c0e88ec9054e32ca1cdc9db07360e760d389b0873727044ee837513b606944a48df9132e067c4b08815134a0bdc1a4828f073625dc71787b70d761c2c0c185e31916074c4c3439b93b6) (ReplayFast.packedGroup 6 0x1b6036813e831704340c5438d8a7a02e41cf4367860233720f6c30105b1062e31d818a8397121c0f64047874e011c0e5836712850dee29f842286cf007c35a894d0bc2156c2fe80b107423132125c52b0d6e155a0e5c1cb008e0e9c1b3837b083602dc68485a10496295c5098a3514be1c6c2ba424b8e360dec2fe837b0836030c29f8373121210a435a840104950dee1b9853f06ae14ac35b86870aad0d9e38d83671402007c214837500ea1ad42fe8a5f0cba25642f18a590c6e37c4300864b06a6158c35f85fe86cf007c2fe83670502092e35386b50dc225641a9860106f618043538a6514d6092c517846908f618ec6ed4367803e0d9c35385fd085201d435a803f12b2158c39282890dc20d4c1bdc6591be10d9e5328a0b13ee159c50e41138136044a0e5c047074e1c6c02383a705da072a125c24b14a90bb62d0842900ea1ad42dc81930cce0a243d0424b94ca282c5358a2f08d21a9c2a641cb808e0e9c0e58a01003e10a435a8a5f0c06178c3c587b70f3a1564231847b0c3e172452541cb83961a0c2fe842900ea1ad4301824b1d761a9c0748c4c84971a0c2fe86a7049611a46ef847b0d820bb42ec8dd30f360f2c6ff878b140d092e04d8a028397007c214854114de282c53286030d4e148c04d82390ec21da42328a5509a611ec3278a6a82271e4429083ce81df1214227406986ca0e6a023c3a708aa011c0778a3f128616845098a570c0a0d94138854302fa185c77b8381016e031c061806914be14941cd8a2506b2044c51a82fb072218d40e5863701be296408c8bda83970d6452d800302b21c0c07e84d3056e14442938a5882270d941388525073628941a181d70412095c38987171bfe1d1436c8e1505b2296431a82f10226318a077c0ef127e03bc1d38455008e148c2d08a0f0c2e0e0405b80691482292420484690c0a17841a8841f0d120eb43d787b70ed21e7422f861f0bb20f242e2839481df0e9c22a824b008e185c1c08069129a251422481cb128e149c2f08521068a16243db876318a60eb42a1817d06ce05a46848487082a344428880ef056e023c208833b0ae6158c1ac864c86cf0d142c487af0ed2178430b80b70812148429c845d09621e0a0e5c5e10a420d142c487b70ec608e404a87bb0e8e1ed439187af06ce19f431b837b02d234240c18939127a062c10880cf06c60bec49d838906b2072c286437b88120dea124c2490b850dee29c8ce284970e9c22a80470b420e0403486171dee015c1c683450a4217842c487b50f6e1eec36387630f3a1d1c125841708d20d9c6298a11075a0ebc2e4887d0bb2285c1c386030b86195c33d84db0c6a10541bd4417874e1154023854308f6193c1c683450b121eec3a385e10c2e030c2d0838100d23bdc02b824b06ce285c269837b00e2037a125c345142a09c41b282d9082e0bc42138a2702920d64125438d8b420e040348a1d14ca0d0c302846900fa29542e486250f321e8c3b4874708ca0b6453782fb1a1228ea023c49d0a8215e44f4838d147e178429086830cfa0f6c3d787b70ec61e74520840908d214f411c8c530e7202541d68483092211ec36085d910fa0ebc301860504d6290c50780330a4e1bdc7418511018a10445f38bd90ac6011c76344918c9e12445214579871a186c2a083450b121edc3ce87630f6a1b1c2f08521033a27bc23483670472314c2bc8095042209ec2f3847b0d8217242ec887d0c060e1c74186571c4e19ec31c89e48bcf150403e86c1075e193c4f845d988de172430f4579833a278a22ac3a708aa15e449f89430bb20d142c487b70ec6178429083a1047225122bcc3a708aa16842ec85e7147e27f450785870b42283c30b85791481179e1d384550bb2179c50085a114260d9430b8a570bef02dc30c45e7874e11542ec83a70b42179c4fc83671405179e1d385a1068a16243db87630bc214842f38a15013608e22f3c3450b121edc38585e10136339a2ecc5d918a225322ecc5e70bb2314452445d98b4231445058a1d04e60d9453286050c461e647058617016e3b320b1c1631915115632085f70bb227f404d86830d4e14843c584550f6d17662fb86830d4e14842ec87b70ec606744f0809b047227ba320ca3f0c3706744f645f7871a0e9a2f3cc5114bd161e138826f13f9058e0b1865e871b3144524819d13ed06260c4838c88cb14e420484650fc513ae2a38670874f252c27583a714ba298c15a8a7106ea14842f0828706aa0e4c178836f1bf628e45168b7f0c721edc6138763030608e21d3c94b074e13ac1408a5d141217944e08a710a42026c53182390ec61edc3c543a79412286c52e85e50a460d3404d8c8b0e1a1d941d34579816e11a4511456788d214f436244eb980615946018a5d148e2ffc50d8a630c2e02dc1a184eb0f321e8c3b48747073e0b6429c88a30fc915963fa8bfe8a67148456d4315870202d4781817d0c8a1ffc00a831489d7286c60b85c900fa294a233c27b1c1911563b1823914810dde1ae85f10b221a720ccc21106ee0662224c469128910ee521810d1441109e51b82fb14810e9e11c8a628743026c49b4395872a28f21bdca6d0b4228620b5c35902d50bbe1bd86af0b0e0bba125c2850ac9003636a8213049600321c6c5490702242477b861702fa0d5c1d58441011a14ca1bece6f0b850d3e14886470226))) (q (ReplayFast.packedGroup 6 0x1a8409240f387021a840798119834a136452240f3834a0e04350810b1482161c0798119174d04962a5810b06461ae4092400d975a15241c0817d026602a40064133831206944a68129926e19244a240f3949203cc4fe4115877e0ef408a41198a8e05f408c88af085a2a92092c0a71e0602d42dc865d034230c208ec535037d04662a4817d154a1034205848709f60a8c2d384f3087a046409940fd805e3b22006c00d1ded03ce302814080c30d1c1b6806081e317f467a401982fa0e0405a8f030c2e006477b40ef86da2d22069c52d01a5039e1b6861881bf39dc2b08e42813b0ee4747840b02ca2bcc22340618416178c33e8061053e07540d540618cfa1c1c1508060811b1474077406195be08a202bc1651cf60ef4287402983a21d0200cc08d0f59005602b8e7900c1002e03880650021000600c800b003a006400585f50052097c10980df070200045bd84eb00fa0302005c0150016006418a80e68017006400a80e70702152414281c306ba185c77b890901e230c40f8823d0016027415b82c90d1e115a078c617018617ac348841108ae1202073c0df056a006206fc0010133057c5ff40978a06142409281288123000c32a401580320ad400a80010fea2fea00ac09701322be459c800100322c840af8bfb02fa2c54082828f05ea0d7430b8ef70702152459d80c3081211a40f38b41099200540a580df0a5e121c01485110942024206fcaf91676181418d8b15023e2cf4651863b032609443288ca4814b0adc28840978002025c04c8aa11a12137c5a040998346000204bc19b00030e440008019014e17d40ae86b3148e30c400c835d0bea029c233815d0d662be404c8b2106d22cec30286cf0c6a2dbc58a809706920a3c55086e90a7a02e45a085450052097c11f8209066208540dc859f154e0c94151871f09f21abc3728e0b0ed21184305818d04ae096430e882905a6302204cc01906ba17d4053846702ba1acc3678099168200a412f823f042a167c08e84d3167a00ac18881e51df100a61428018800302940008391005200642fa80a71862025e30b8ef7027615f42a4801907022424255835d0bea029c23385310d9e05f40b78855015a341404b80e516f502b6305837c80530d0c00c815d07061524367835d0bea029c233853114c6286c51c812f05b21d043a287210f3a0b0c52984770052112c2ce83bb0772142c206840b14d2134c0c58a6d145a03c406f84cf07aa128a052c001072200641ae80a70bea119c0ae86cf0a620d0c0ce89f5152a2adc54381af0e8a1e7416183a1155200a4225859d07760ee42068ab909a62af4078813d0a0d00060528391003217d40538383102a000450d8343015a0b646188b72815b006440a8001143609c41b285310bea029c2a480e714c61b3c1bc817d0e7e1d14705879d0586294c23b8029089616741dc83bb081a102c328822f029a0474148820905dd029600c80a507221b3c1c1801900022ffc04cc5ed05d2111404c40a5872200642fa80a70002067455e8a87156e02946188a8e814b0d0c0f687450f3a134c16183a115722aa41dc80288133341409a860a812f08cc1cd401b8626110200cc6ad00f207340be8019148e2b5c2a483810fea185c77b890915f202dc0618b3b04de181404b801b16420da476687130e12026406f80ad167202940e484e7167902b61a68cc681330d6c05b8af915ae2d040ac80030a7203f438181d70c22023459c85d5081614c46f9401b8032073404b8b3b0c2e02dc3fa8af915ae006c6848b39168214e40eb40978fea2be459d860515ae082c137834d1dee049c30b80b7148e2c54082821916420da417a828f1d9a0764389871509ea13dc33f86810dbe1c8439580f3030e18fc15782d50132025c2c580ac84331fd457c8b3b0c0a2b5c1378617018602dc1c0854912123bdc684814d168214e42698b3d03ae2ce405283bf054a059414a8f030bbe1a4c10c42a5968211dc26d8b328433030c0a680a5162a2d04523830309a62cf42978149020a0e040be8219011a1a7c19d81a9054a0e6c0728d4c854b16bc3468031194e327c3348ca48433170c14a82e11b29075e1a685e501360e7c3bf8c8a835709bc0d541cd80322fec52341c9915e2a9421681c8803714c41c0854906b605f40eb82191dee039c28881510292123445782a50bd20a5400d85c30b7a0b9a01ec2e30c2d006601e81cd027e00f41c18018839b068c50441c98a62191c08c83bf0eb500f60d1803d0fea0e9a01ec39106860e9c01e813f0df2185c05b82731436298c0e68a38807b185c06180b71dee15240be853104e6342440a814d1436298c1b283e10e2e1d141c482f1066a0d6c14881c903ae00f41a782190f510e9e0ce807913e9039e0c980e68743118c23b86250b922aa21cdc16508960efc2068010828b190c0a242eb86220baa1cac0b90c0a14ec3758ecc866b0c0451642958bd217bc08e41638682058a092c1250d5507a61978049866a0a5402441cd8416181412b87170e8a06ba0dac39f1cc62dfa02cc35d042208f4706837f0526073402c86090c0e1ffc28181b483cf196c29c83690c0a1ba455086171dee02dc09384610eda0b5a0ccc6b90331073e0808c26833315241c08b6c80030dfc13d821106ba00040648231033239f40e781e90c12079a1c8c079008d04fe30b8ef70186) (q (ReplayFast.packedGroup 6 0x33477b8d0905ca016c01080770fb60b1474d86f30e3a06840d189b5135609d43cf41a1834611bc4d540af98061ddc5cd81a102360f7c32789d9076a324c60d8c99195202bc65741a5876a32e20d0cb9b0101067e1348199810e03745bc4185834603120bfc211111a38320a2c9b5018b031459a814509b62d0a0a2c0c5166a05142718b3e828b0514551819b00f229220a2c0c5166a121c16584ed149103160068b45018a14fc23d864f0289052e29f8434828b01ec52484e7167d03165a1800d168a031429384d3167d05062e48dd6818b00340628b44825b163c39e412986fe06ea08ec26b0556088c1128c1e82331fd4006800103310456294855e81f72ab407d8ab282170c04139835f0bc606cc0c1822a81f709cc1a0852308d2026c2f28409084a1d9c3a3870f043103ce3fa81988193038c30b40c588f63b0a05fc00d18a20002054c0a9151a18dc54840a98c7217ca04ec09d057236443398de8813b18d433582b90cee364a046c67d011902462f185e115a9016600689b28057003459d401395f604b4566400d812200ac0098059001a1fd40d3898c80b300ac009817e805706940d38013015204642a58bff00b2136412080c509c2290c2a4817d090e2a940a2840b081a0a8c08a85c307662f9c2dd802a80b3069404e81190a2e004c2a58bad17fe13643fa8ef7048207a40a88059053a08345d684d90482031428b8a310c7213a46138a3d02022bec0f3409d82320272054c11900262eb204ec1a10027004c04e87f509d221e204ec119012202fc0d28119013a042c079409d8232004c04e8239129a18e428c874d038a25046848afb127a073c17b893c812f18f400cc1df01a1004e00981190281004e00986b306ea025c1ab829d0032004c4e08289013900661d583a91e0603142dc844113823bdc30b801905be03ec0548e6f170e08b45ee409d8a9604641fb4013834a152c0098129001a02740a580c509b2029c30b80b7026a2864537811d14c22754236860509d21ebc528876908420614064414b802602a40794129813a2efc0cf807d0b4502765198013802615241ba89091dee04640948939018a136450c814b0d3608cc2708477013a285a094c1190026185c05b81c906a215241ba89091dee003409480c509b206ac503814b046613a427089ff140a11dc04e41ab89b219f4606820b0c9206aa094c0130c2e02dc0e48119025107260068119141628741a3820b04de13645378a651a1214dc236860503b228ea0d5c7af0c5a29846848a368027046400981c9033e06ac238418d831a262a0aac05102a9076614783690aba13e40ec41b586d606d20a0c1a5028107260cf81c883cf069421d41b584de0e520a0c19f028103160cf80c5051209320d0c1a71491031608c81a10fea03120d0c119021606940d084d913e5068608c81a50282046408581a5049a04744e08617016e079c26c8a6f034206d453041e78232079a126c119034a042c26c8241834e29120f4c1a7141d079e08581a509b228620a0c141001a2792034c3871af901661388068806709ec1bf81bf0526016413285df0be207a40198e1c81a7079c06941b38c7206ca10ac33f0429068608581a083db0cfc0f6423984ba185a117c697168d06fe05181be812f0cb404b418982fa122a01ec03d15d5050614e818881ff03fc0a0413385e6063a08cc07f023204ca114c5e31561028608680a084331b8c1b3421586c62f4a0f3c18103cd05fe0d3819f151103e6091817f01f107c635c8d6a83cf14b4288840d01a5079666b84b51b89075e6c582231a95075603d849a823304fc08c418b8956061e269816881430bdc62c4091812202845d6829d01420624048854b0ac902860c380a1053a1fd4006413389d21b02050c091053a04cc04881d30f11024614e884309b20242024c37f05260d6413d80a70092098c17c404986b2084413d80a7014206fc120851b00920042062c10b09b2062a050c217018a10340508092819311dc7474049819201220e8c777171107362f08238822b121c0be852d18ee102c08a41bf84f608441ac86c280b7017c02d4189801a06fc5d84091839a062401e800d033e05a40d289f3012229e42d48abf0c922ad20e6c19f031200f400684ad0152006c4b2894f0c9225720e4c1a513ed06fe2568bbe835719244f741a1834a296a0c6c0b913a5062e0d289f2831300345d8818789d202ea0aec0a7047d04ce0068788807b00f4006819f14fd00f6006803d095a1bc2048c2871dbd00f6006819f034e2a02006c03d0122069c006813315ce0f4c26c8ae8826707ac25584d915ed02460d3800d007a25f41e980f2807b00340d3803d01220694506409183d60694507403d849a0036006813f0079003600680910216069426c8a2a812300f40998549001a0acc0ae828706aa04d40d284e114520dbc04841358c2e030c1c080ad80de13aa048c52d1dee15241c0809106c204d420580ad0ada2d8a0aec00d0266152415981a5144e28bc32489fa826b15241c0852d17960d82099c00d034e0694510403d801a069c09a803d0642263201ec135001a069c4c68969007a04cc4cd41418c660a6a09ac00d017d04ce3248992824b04dc5fa40bf834a24ea006c00d027e049202dc05b017e170a092c00d023312ac079c4d902d100361c081a7001a1a8407981190702) (ReplayFast.packedGroup 6 0xb8c0cf86050192118c23b843100da06b42ef8381029208ac26883cb055e358c0a0805682932dec27540c98fea0a1409f81a3033e02b401e800100fa01b423581f080af1fd40c980a71cee032402b4141800200f43fa856b05b904d6292809b041900f608a814902820dcc350803d0a92242477b817d03560d5472881a7026a06a419d82090392093426f823883930d4433e8e2f0f5e18b419084df043506ae1b986a103d2095c71786390f6a1c8c31f813f05f1069e1428e32807b1fd41b986a1007a069c68488150356137c17141a78fea05041738373007e0d541c982f105920004170828f0d7604145bb82e282831fd4000814105c20b243c581a70f6a1c8c31c863f027e0b8a0a0c141022b01f408a41418c2e02dc0a0860504de13c4235807d00d9069e0f58617016e1fd40a082c50a2a00f20a0c141050e07220a0c37306a219f43fa81a7171e082c31686a102810a1e684829f102a137c0cf427d82fe1814172425980da1b02021c4ff0085092e1938884842714ac1bb420d8bc20f3c60e41d5833a04b2052c339014906de280874e813f020c76b40938426027c049840f0b8d053635a8e8c82371354152411580da000409f84ed04310396171826f05f103461668f28815b09c403bc1a305c501b603b811500ee044c0368c5101ca2cbc30b80c3016e0e045968469081206dc3d7876916e214e40568b308183068c05dc079008d01b60d1861701863bdc05d806d008d02ee08a8076812f14e43ea406f80de053203bc0770fea025a03bc0010176046c060807701a1030612c81a300f2083205dcd09102a030410640779dee049c30b80b706e60b0c1b4861900ee0d54143839305e2075435080ba83ab149414787870d762d943d78105056e1c9c10681d505ae196c14d41b7966a307459641138836030c176806f036d039613e86b5022609f4293841b0a8625642ab80e50b421e84196411384fa1684125832910c612e4151833516062bfc0898ac6866b0ca4431813f09ce011a196c4290b5a01d2194c6b504f9092e13e824b027e16845858a1d0a3e041c35a85a104fa092c584886309722c04565846908120d3404d85e50b05092e1b9841b0a862f5c072824a84fb09f42d083290346137c57b4329827e0454023427d84fa04fc19481a30b4204fc13e832915ea3b6423d84ed15e10ca62d08047098e285a13ec27d027e045415dc1a3008d09f62d0813f09ce283a0ddc78b0365037e70083da807f09f414482ef04fa00fc144801f131500fe13e8283007e0a244b3403f8d6a0a24141827d04d615a419480d70bc61a0c15d852908520dd40dd85410c06037c01f80391902345424185e30cfa26144c189510a3a14f41ed87950f5e114439c43298d06150c20d8373105e003c09b8bf906522fac2fe43298bc631340c18cb68577178c34185fd0162313415d8980859b158456242a38bc6178456142298d4a08a453a4291851e1ebc38c873304160bba0e5c28f020a2e02097c2e301720c5204cc12f01320974180824d052203dc0008219070a2ffc0be8379033e1ae430b87f50bf60b6c05b82e30ad61b4c30c82f881ef300c07b814f902a300207bc05905f60bca04cc09902be04bc07b81499dee185c0a4848081ef0c1402c40a380021ae2035c35906761c0c03580a30652237205ec3f10e921e04166400d890e14ac29f833301ee072c28885d3017a0a8c0a781390b763bc2000c00d0001011e0068046825700340954325801a2daa191c00d0e9504be006812e864300345954315801a27d217cc00d14110bce00689a685df00344c442e7801a2b22172c00d150d0b8e0068a1a85c3003458742d9801a2d5a16ac00d16a50b4e00689c8859b003427742c9801a2bba162c00d16250b0e0068b248573003459042b7801a2d3215ac00d13ad0ace0068ab8855f003453442ab801a2ca2152c00d16790a860068b5e853f00345ac429b801a2d3a14ac00d168109ee0068a9484d300345474263801a2a8212fc00d12c509760068a4684b7003459c4259801a2cca12bc00d15a109460068998849b00345164241801a2c6a11cc00d163908ce0068b14845b003458f422b801a29b210dc00d147108660068a70841b003452941fd801a25e20f4c00d15a5079e0068a7a83bf003457041d9801a2b5a0e7c00d16b507260068b26838f00344e841c5801a252a0d9c00d13bd06ae0068b0c834f003458341a1801a2be20cfc00d14c505fe0068ab68283003458c412d801a2b0208dc00d16a103460068b4a819700344df40bb801a2c5a04bc00d15f901de0068adc80b70c4413b8019012e330c3c640219756384200cc19f0c7a09dc01084fd025a08fc0fe8018804300340cf863d04ee05fc1aa83290422389c13481df059a00840a0805b008e0684065847f017608fc39e859707fe0fe403b80d10eee046c25489d9076a32ac64a84df17e102ee05d863c834b27640d240cb819611ec5ff41a18d82032c3ed414184d20f7c071847c804318f401080bb838e02ea068c0cd05c902ee0ef81fb01a1016e12d80ba804300340cf863d04ee05fc1aa833d0422389c13481df043608fc103873d0b2e0c442bf8599008e0084065807d030a1b0402d80af801a011c0d1819b07fa11a454c405b8346066c54486390281008600681df040e0c44023804f0c06091c6018541015e)))) (q (q (ReplayFast.packedGroup 6 0x2fe03d8a770bca02b45428063151a0c0404d8162815b01ec53b8063151a0acc05686b10d6a2aec0858a9c815b0acc2a08063151a01ec53b8193059e03ec54e407b85661c6c54e81a300f227c2031c063095a2a72031c2b300f611e40568a77050a00cc0538e2701da018c06d40ad856601ec05f85411576178c13984350352037c0fe8ab280f702fc55d8aad00f602b453b407b817e2aec3f787bb0e8e1edc3ce85e1068a00cc54282710f4e095c182807b13e102b65568135156501de0a781a91b7900fe00080c88057015c144800100560754062402b84fe00fc1428289015a015c03b82630f161ebc70580dd005501de142827f051202b402b8093033a01da12bc1a10352189a128c19b008d020e27f80830a0a31e20dfc1bf12bd08e611c81e303b236ba11ccda30392370a119c5271815024604880c4846314fc02187c7013d08b66ac81d91abd08860f48d54842b35ec0ec8d84841b0f7c1d8420b87be0f42035c3f100d507f6235806a83e7138c03541f189ba01aa0f5c4db00d507a61f5806a83c70f9c03541e187ca01aa0ecc3e300d507361e6806a81fb0fcc035400d8d62003206ec26f0d15030e06e80fc808b0114061415d850a05720e5c4c10749044e089805680c309bc030418d831a25920e4c3ed00d5071e37580ee82c30d4433e81610f150716272806a837f06744d741bb833a26b20d9c04f033211d43d941b182fa06ae0d1819b12ad06a62e4806a834311bc03541898002001208ec11d0a5600120a8c0f902f5053e1e5806a828330cc0a08c23044630fa0a0c221044a3462086c457002103fe13c829681ef0ebc03540cb83ce09a4181811a80ef0b941368001025a05fc13e879508d601ec035406d89da01ae03580ff01ee1b02035c0770d8201b4035816909be1b042a180cb076e011a035c6c100d61b0403686c10a8e1ad4086413b8d6a2932065c0cb07a61b02065c0cb0276150436082ed0219032e065858502771b0435a806a823f121c5ec410d876e1ef207fc25907061f6c360806d00ee1b04255854302d2134c4dd864f19c22f3207bc06d1351025e04b824d021a0aba04bc105012d03360cd8a9e818f14a423c8750816f139c4d740939806015c5ff40778d8201ae03680ca807f00fc06381a080b300dc0d0807700f20bba01bc03700920b8a01bc2ef007a00da024c079000900de0cd82e480370dd40d34005800a30041fb801b172206ca00dc00500360bcc1fb8c01006e0d4433e831911520e640fe803f04161e2c3d7862d149a094201bc00507ee300418c800518020dd41a8825f00360bcc1b583f700920e4c135803f00b20944455803703f901661ba83510cfa0bcc1b58e2f052239440fe40498d0619f41aa8353071e07f412881bb0bc60a3c17b86390f6a1eec39d8723099a1d4a00dc00507ee30041878141000a30041fb825f00360bbc0fe830f009211040d9404984de00de3c587af1c161a2c0e3401b800a30040f983f6800b006c002814f1805001600d8c030092006c17984ab02d2196c77b812700b20d8c07b80051e061ae4049805905e60d0c0d781d305dd001625581691dee04ec30b83810a9203dc6fa86db00d61ae405a81b1000a00da035c2f3095605a432d8ef70276049c02c836300d6024e39f872718ba0b5c128828d060e134c15a406b870201641798363068605f40d78cdd05de07f40c481e30cc618c2024c04905e6006c02c8c0309563bdc30b8615062e05a40ba8127027609442698c5d056a1ca43958dff0e8601ac78180b50b72199c737862f094e144c2978787036501ae18b82510a920bcc02c817d1c5e08540d9827104e60bbc0fe80cd01fe0622024c01b0622300a00dc049003606cc024884300920c4c024835302fa01ac3f882f280d701241a983730726185c05b82ef06d20a0c0fe8619038d012602481c504a20414181806b0366149431c8c271dee0bcc0a884df02d101ae02481c504a204142a483a90d6615dc169811f038e11fc2348cb080930f4c0b484db00fe032a019c359050a06fc1bf8049042200cc149826504c2024c0f0806a834b14840e684d70fdd05be292820c80d708c403540f1864603c20a0c247007e050201bc4db006e032a07fc35d042205bc07f86cf094209dc14c419385020dc41cb832b073215640fa80e304c1045608a825682930c34140814186de330c1cc411d8a56000208dc11d159d04562f1822c81e7066c13440c980ae04b2061c5ab1a4502f6300811f0349025e083824080df125c05e40578c2e3bdc04b803d0056030c05b803d0fea025c0d0811500ae076430c836900de0ae204bc11501920d9404b81a3027e185c2fb819e812f015c01e800101e6025a064c7f5018f01e403b402986ca082c014865e815b076403c809783460be202bc057007a000404b80f3008d025e0d18097007a000416d80570002166c3fa8e76812f00f404b809500ae096c08a8521007a08340154097986200f43fa81a100f2097404b86050055025e08a803d04660d2c142823f0372015c12d80970572072c39187b51839025e08a803d00ae096c5bf87af0ed200f430b8d09005602dc04b829480af00f400082db0a920e0402b803d0fea185c06380c3027e097400082dd050a175c2e88b7b002213ac2e082950a5a046a02bc285027e1fd408a8345015a185c06185250346) (q (ReplayFast.packedGroup 6 0x25d2000c0af0b9a080c10285950b1e1644074807909fa0094034800b004e000402b80a3012204543df811b05520a9a034c025040603a427e807901c607dc10285950b1e164403480910d6a015c1ba8393019203940cd80ca80d3009403c85cd0146009e23c806d008d009603c80e3015e15842e683d903ee080c10285950b2603ac01280991aa635f406e8d86804b0814075820301d213f407180af0ac217341ec81f70b2a164c2c785910afe11e413380c700d20334013800b187231c420e82270049009e06e807b19d230ac63585b1083a0894013849880f70aa411181bd00f60b1c377841d039a03646178443182903766a18d0d0df631ca066c14100f61074621406988f2099c07580e91ab601a41118225184101a603d85e100d20512063c2a700f636ec20e8c2d1826310461b86fb185102be2b085cd07b2163c2c880af1b9e076416840af8b9a163c2c982050ac20f6433b8d8303b235e2041c37f01060982027c02f010e013c05740c38336079a043c08f010e1132060cbf303b22ff205dcc6d03b231ba059cbeb08f902be0868eb2810b091412386bc80e30324244402b8b9a118c2ca85930b1e16440158071010a08d4184816502ba02540578525016600e41ed87b90d9615bc080843300f208ba059c1fd0bc6077a057c59500e217342c7859303fa02140ae80af08c6059403c80c30c2e0ff2057c071018e021604280710b9a07f40d080c1166d01ee03d8ad481232f2435040858b9a07f40d0857105a901c62e681fd0342270c00284630b26163c11a85290aa60012015c5cd03fa16440158071000a1a644e940718b9a0684038808500020b62042c071005617340fe81a10b221a645aa4071805617340fe80c700e100ae2e681fd00560014038c001039d00ae2e681fd0342118c2c9858f0b2200ac03881dd02ca10344e986cf03dd01c62c7859100c6272a015c5cd03fa068423185930b1e16440388267005501c62e681fd0d6201e40c28a6480c71ac4133402b96aa08d41674029810a02ec014802b0512068c066402b8176057c0428289050a00ac05980dd01ce14a429385510bfa0244057806302ce05b466a8cad00e23a42073c02b0a7e154c23d80e680c702ec042806281cf01b405d40dd80561ac4059c0b30056156405d8085005611ec031c1c500c502ce4ac802a8053039c0428289005603b406e814509a6150401480b3010a0a241428a730bc609ac0d480df03fa2a6a076c19b0175039e628802a81bb068c05dc02b046e02ea048c085050a02440ce8228812f0afc04e409185120a140484063833600a201fc00500f2024a00dc01b000900ce0c4803f043600cc10c403f80c6025c01f832505420aac120852505fa309a031c01d01e500fe0cd800500ae00fc084827a807b066c0cf4033855e18dc292824d012e31a200ec05700090056019821b0312086400e82f9033e08ac00a85e3007a0b8c77b831507b61ebc393888f1086093201ec1b5062a044c0024033833e007417c8189043200cc1718005007a0c5409780e680670524002401d808e00cc00e8218806700540198ef707ed00ce0cf822b00ae0c540cb821b025600cc1268e2f109e223a019c057062a011c053803305c603bc3738dff07d20f6a00ac063045600540cf4063843e011a00ac1eb000a049c0238057051211dc0ab8315029200541718063180e0be206dc22d00d60882064c3271e3d03160f284b70966333a05fc1eb02d102ae6fc8353065e2f241608117004102a661e806b1889022e04580be8107085c10880aa802331846808137001e0c9c19880110bf22df2008cc61066234040a18543009e225c00880a900fe023c7138083093603e205fc42f082102a60438eb3019e0352032c469004706ec4ae400b817e100c67980a90016321405f840319e619d43378cfd19f233ec34f82bd018a33da005c0bf00fe002c23a816d008d002e05f807f07f2008c032800108ee038c074804700ae059c0b68cbd190a03d40aa8e5f00160b7c1d985cb01e1008e05f807f08fe02fc209840319e60ffc67683f919de07d466d80230b0201342d2820b0eae1dec10687490cea123c6428f1719f102fe05f8cef03d233cc064820519d5032605f8cef03d233cc0ec8ced0b2638ec3398cfa817f0f642db85bf19e619bc67d405d8ac20f62011c1eb09be008c6798cfd0cde33ec05f807f0d3e011c23a805c817f12bc0118cf30cde33ec33c8ceb09be07ac26980bf055e011c1dc852d019232f425a8cef0b7e0fe430940c980a20b7c0ac81750559008e0f583fb19de12cc67d85b519fa1a7c01140bf817e32f425a8cef0b7e33cc257867519fa19e467c869f19d639bc67b830b018b10643068cf4817f33cc03f8c5f03d233ba011c4b5197a12bc0118cf30cea19e467c8e7f19d5008e67b84af07f6100c011807f00fa0814677818f19d612d42298cbd03a206440b88047086a067a054c67919d5017602e818e80970e0c0d18047009601e4004404b8346011c0258543015204fc32780ad80fe11f2054c1a3008e02a40c589c48153068c09f804680970e0c00281a300960464023407b92e2068c023819d027e29d2031c1c701b900a603d8a7700c62a3415980ad150a09bc05486b10d6a2aec54e85e3060200a2054c2b30a8201ec53b8063059e2ab42f280bf153a007c05486011999) (ReplayFast.packedGroup 6 0x4cc04d81ff0151022603c807f009a268c00380fb047e02245bc40fb83f607fc0e1899505ee03d60358d88811302240038057047a31841aa81be81e707646de40f183d201ac6cf40ef892e06fa053c03303021c4204fc02b08d226b2014c07b0051019603d800b009618aa027c48701d100c6005804b097500a6038811e800f029c08e803301e60244003804902f205cc04f8cf101963bdc03c80a7006600ac01184691b19005e032802a801f05cc0bc807b00f200c40678195002e003c09140078052012404880a70066001a014c0ef02f6029c0198091009e047407980f1080a00a433b823881e7166c03f800a81e3130c04e40ef812201e4021807f06320b2c07540ed833a2592075c1f3037d00a607581e3005103ae6ba81d91afd0016329848702e603aa001c003000903ae119800481d31d6400240e7912a0012008c01100090396203800481c7052c00240df8366001206ec231000903660ee8004813f027c002400d801a0012021c0430009035e0db8004819b177400240cb9d760012064c1290009031e1ce800481870ccc00240c18272001205dc423000902e621a800480eb01d400240b3904e0012057c415000901060208004814f3b5c00240a398220012050c95900090266628800481273b0c00240919db20012045c15b0009021675c80048107193c002401f803e001203dc53f000901c6293800480c71ac400240618d6a001202cc47b000901262ac8004807f1554002403d8aa6001201bc551000900ce2948004805307246b9401d8a82001200dc005046e011a00ac1a10055004e4b289550a66254a002c01302be024c00a8355000a00a41b7801302be024c00a800506ea069c04280130036018c038401b80f600fa00ac013003a00140c48015007e05241b8819b025a09ec17e86a100e1005602c801504de001400d807d002a178c009815f003a06a406f81fd007a05fa00dc013003a06240cd812c802b020c009c01b007e00740248315002600541b680368037012401f807b049a007418a81890432001417882f70036086c17c814900c200da00ac03f06ea012400a8013006e022c10d85ed0cca180c0198621031200fc03d8037009208641268e2f0f5e382c072830d04a900ce0c48049043200fc03d824d1c5e1ed439187af0c720d4433e8047000a00a439980330561022e0c48049043200fc03d824d1c5e1ed439187af0c720d4433e8047000a00a4147862d197e00ce0b0820903720be41aa80a70475004e024803f002a15141ba8189043201ec1268e2f0f6a1b1c391863906a2011c0028149043600cc1478487002606a433d8657098a2b62042c01d031204b418c819b0431020e00e80c280f712b400240718a4a00740cd80f30e0a09ea034c143133d018e18182fd0589013e2cc83c6809b0fbc0a38e610cca0baa025c0011c7501160228b230009011601585e1000a009c05885fd01361ad4626402b8056256c0258991008a26ac0028ccb04a101161c18044809700ac4ad804b033a26aa025c005009615a44e2404b800a012c4d084d3029a05a2025c28f05ee012c5b289ca809700141bd81868057012c4d08d0902d200ac26f8046809701344c8802b008e0bd4147804b1356041400283370d76272a026c005009604ec4d5404b8346011c015c02b008b012c4d5402b800a0e0463081690d6a2f3426989c4804f00ac4b6804d126e009c0228168809b00ac0d1896c808b0674255894e80570014013816900560dec4bd402b804e05a40158975008a253c002804d029a25aa026c51d000a066c49b8ccb014225a2022c3d309ce24da015c005004e0e2c0b44027804e00ac4b6402f80020bfa013c027005b01fc0f5402b800a134c2b48974804f068c49b400380a2149c0408055000500962d9800b8b9e00060fb85cd0ac20f64102802b0002163c0058d8b0b22376c2ca818f0b2636ac016810f0dde03646a285cd1b7e080c0268245004a0484013400b801600042e6856107b200ac2c985cd040600966ab81d91ab9002e2bf85910b1e164c0158205000216540c7826b04460094379871d0dde03642b085cd07b2002c307802f1b5a07646e0402f8d7a1a7c1238275005e0e1c6a0402f848a37146bf866d1b85009601281bd17de35d2005c595005600040c782050b26163c2c885cd0ac2002c01481f707b2377c6d88d471ad6371c01286ef0c1e03640428de0804f091c35e8dd8801700140fb8001040a00ac2e6800a804b00b412981d7021e35a41118dda801716540c785930b2215842bf8db11a8e2f8c01681c10dde036400586bd048e09141ec8dc68017054c05a8de101ae011463d40018016000400285410b9a02ca005c001000a173423e85290ac20f640fb82030b26163c2b1800b011600bc012802700c625cc0278617129e020c3148967017202ea031c5cd0b22163c2c98595040a080c0fb800108fa0014005802f0ac6022c2a785290ac20f640ed8213009e01c435e80570d5e018c1ce8be513b20302031c00503e601b40f58169082a13040a8894680af0c9c37a40278d6a0012012c5630016022c00080050b9a02bc2b083d90b26163c2c885e30d6a00bc002847d0a5207dc1018063009e185c0a282730176020c0c6400b815e080c10285950b1e1644005811b0cee0a9a005c5cd000211f42c9858f0b22176c10184fd03e6))) (q (q (ReplayFast.packedGroup 6 0x27c60e831d0f5e1da40038005131a1b344ce85ed1a12180c4ab86850a7a0fbc1e48036800f006c1d68001005610240018101009e26bc0838493127e1ce4255853d12ad001600d800301320514000802b183a1ebc3b489ad02de025409a896d000a24fc2558957071a05ac4be4005803a006c0018099028a000401589ad026a25b41ac816f012a102404f831d075a00140388487015e013c05282bf048606c40144005803602dc001c00300360014255802d02d1001600d8005070600040158099068603b43f787bb0e8e06740038953008e06fc269816905d225541b182fb035e0e8c0048950800f006c0ce80010056026407687ef0f761d1c08581ed004e254400c801b070603b4180829d033a000401580130306001a004c16b004d001600d800507060254000802b013203b4003c1a50045001600081990c2d000e15d8001803a02e40018383001e001c0028001009e017400d8052800b0074019803d0036001c21b80050036003c01380030706001c004817d0072178c0764009803a00cc06180a300c6002421b842b00c900260068001803a0f5c00a802f00360dfc1c086290516000400540078006001c77b804c800f006c05f801b003a003c008800900a202044598035000e163400b802501a1005e00d8003001e009c13983830086036c06482011dce0272003c01b0006003c01382730706012c33280db01fe0804003401187ba017c68185ed0b86006c0048796801f006c022801100060e0c00781ad01d5004600e801b001e01140728041002200bc010832f064e0cc423989d9002e08e410181ff063e015a00bc01d006604c401d824b086e00f2008c01b006601140078055006a0f1400b8003070600440244017803605f435180850af6087435e801680ab006c02080030706003c0228015000e002407f8d090091010600d80030706003c022820500ce010400a80090092185c68480df024a05ac18d4041801e019c020820100a9013600d838301d5003e02280470036014c05f4005801e02fa001c003000a01bc022801b009a01b449f4003800a006c0018169002224fc27389af003a022c0f8400381c6006c008893f00e63bdc00180b680e7006c3424011802201be00e801b017202fa001c01d0036000a00bc0171ded016e031805a80b301845264055886e10e201bc409087d006e03e801a801700dc0058014806f006c02440158152016405f400180fe000403c80550029000603f8000802f170c30b80b50396023c01b8494800301e402a8001002e01cc037400182ee0002039c07908f9005e02e8079040a00b40b48011112e0fd4027801708b201e40188d5701de325a00bc01100f2005a037cd650cf2352a02ec173000100960318024800301fc02e83c900020f5a02ec07900ba015423e405d80f23bdc06e806f006205a4025805c80df00c403c80dd02d23bdc03780c480bb0174037c1fd004500960258025018100c6065807901ce00cc056400b8062002a035c07101cd011e03f80470036015600880be808f006c23e8054808b007405c4017802e118c05140178056011400b8046808b00ac23489d3008a068c04f401788d200742318017010612ac0c389cc802f118c065801680d3092430b40678066024a02cc059003701e4036801a80cb127c34a405d80ee008a02ac0710125010e314828b01b5001e021800680a701ec0388054809306ac24e40318b6a01d2008c001079201ec01980b90012121c2528653002202ca004c00900c200c2021c04303b235da021c3c903c2026a004c07900120122018c07900d5004603d813d0982029a002c03301cd000603d8001006600fc03080108003000403f807307860f0402e8004802312ac033800101c201fc03c80eb001f0244050848708fa10ac063400781623602000c0010022001c021807f040214141ec809d01322eaa003c00700fe01e423e801100ce00cc007805301ce00c2029c07b090e03a408880d2801f01ec019803f03f20804033807300f2225c06780690286340400784cb01aa33c404340118002001c008807900a60194021807f00d712ac075406580fe01cc03d8079063205ec09e84bf014e11f2029c07300f6014c285804309fe03e425e817900fe398404b820680a705cc03f807b0205010e03f807b090e03a40b9845a8023004424380e902e6194a008c05303f600440a18042802301ec63a84ff007e0184000807f01b601cc03c801080a7000403f80db00e601e40298319002300c406780110c51014e000807f095e057c02984cb02e601bc0328da50cde3682032c06b049d014e000807f009a014c0e98043806201841cc403180fe0222000c07f0002173c2db804b016615b40188143040a07fc101807b00f203ac05d80ab0c96010c33989d90429010e4ec8dd480130334019847c800f002403f806500fe035c00380d900f2010c18c80151aea19e46d4404380fe010c1658091011301e4075400980fe035c00380d900f2005403f80430596001c048807901120022032c04300c9002606b80d901960022058c06b1ae501be6b98d8100de3272054c0a901fa03c2054c0a903c607246d040a981e636a204dc1e91ae5022603f84130f9a013403c80f713460224100820301ea026c14182fb135d026e20980b112ea026c054408980f201fc07b84130f9a001c04480b112ea) (ReplayFast.packedGroup 2 0x2600d80010056000c0a287af1839001e003801b0091001e00e801b000626b400281690a7200040158099028a148433e8409013e0d4460e831d026a02343d783ad12da26bc3b4873900e2120c0748101022e2634366803f133a20544ab838d00b625f2002c01b000200ac0018099028a148433e89ad0812)) (q (ReplayFast.packedGroup 1 0xac4d684090132051433e8521000a05a429c8009000e04d4269873912da26bc241801d00360004038817d0a220e0430b8069041e023c58280190da9) (ReplayFast.packedGroup 0 0x201ac02c801b0002007c03080310179000600d80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24263 : (runProg 6 (evenMask 217) (s24263,get4 s24263 0) p24263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h44 h56 h60 h64 h68 h78 h80 h84 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s24263 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z4957,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u68 Z1860 68),Z6610,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u68 Z189 68),Z4247,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1235,Z5224,Z1235,Z1235⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7166 u64 64),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z459,Z4571,Z459,Z459⟩,⟨(R u60 Z1426 60),Z5557,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),Z7513,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3503⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4817 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6114,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2525 49),Z7699,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3726⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,⟨Z1107,Z4980,Z1107,Z1107⟩,⟨Z1946,Z6949,Z1946,Z1946⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z277,Z4362,Z277,Z277⟩,⟨Z1311,Z5263,Z1311,Z1311⟩,⟨Z2182,Z7243,Z2182,Z2182⟩,(R u127 Z3244 127)⟩,⟨⟨Z509,Z4655,Z509,Z509⟩,⟨(R u29 Z1477 29),Z5658,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R Z7538 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3564⟩,⟨⟨(R u16 Z784 16),(R Z4840 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6214,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z7735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R Z5004 u103 103),Z1145,Z1145⟩,⟨Z1969,Z7006,Z1969,Z1969⟩,Z2979⟩,⟨⟨(R Z325 u8 8),Z4434,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1354,Z5305,Z1354,Z1354⟩,⟨Z2231,Z7310,Z2231,Z2231⟩,Z3325⟩,⟨⟨Z544,(R Z4741 u8 8),Z544,Z544⟩,⟨(R u29 Z1502 29),Z5738,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7580,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3615⟩,⟨⟨(R Z907 u20 20),(R Z4866 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1760,Z6390,Z1760,Z1760⟩,⟨(R u113 Z2616 113),Z7772,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3973 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4211,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1195,(R Z5030 u103 103),Z1195,Z1195⟩,⟨Z2001,Z7089,Z2001,Z2001⟩,(R u127 Z3042 127)⟩,⟨⟨(R u68 Z385 68),(R Z4523 u103 103),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1402,(R Z5483 u103 103),Z1402,Z1402⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7493,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3455⟩,⟨⟨(R u16 Z566 16),(R Z4778 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1553,Z5935,Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z7655,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩,⟨⟨(R u84 Z968 84),Z4922,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1819,Z6486,Z1819,Z1819⟩,⟨(R u56 Z2748 56),(R Z7814 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,(R Z4007 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4043 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨(R u45 Z1873 45),Z6667,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z226 65),Z4322,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1244 84),Z5236,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2116 109),Z7205,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z475,(R Z4590 u103 103),Z475,Z475⟩,⟨(R u84 Z1441 84),(R Z5564 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2321 109),Z7518,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩,⟨⟨Z724,(R Z4821 u8 8),Z724,Z724⟩,⟨(R Z1628 u64 64),Z6134,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2530 49),Z7706,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1117,Z4984,Z1117,Z1117⟩,⟨Z1950,Z6956,Z1950,Z1950⟩,(R u113 Z2921 113)⟩,⟨⟨Z292,Z4384,Z292,Z292⟩,⟨Z1322,Z5272,Z1322,Z1322⟩,⟨(R Z2186 u108 108),Z7254,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z513,Z4675,Z513,Z513⟩,⟨(R u93 Z1485 93),Z5688,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z7543,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3574⟩,⟨⟨(R u16 Z796 16),(R Z4849 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6246,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z7742,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1149,Z5010,Z1149,Z1149⟩,⟨Z1973,Z7012,Z1973,Z1973⟩,Z2992⟩,⟨⟨Z332,Z4450,Z332,Z332⟩,⟨Z1358,Z5426,Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z7316,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3335⟩,⟨⟨Z550,(R Z4745 u8 8),Z550,Z550⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5762 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7625,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3620⟩,⟨⟨(R u84 Z923 84),(R Z4871 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7782,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4218,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1200,Z5037,Z1200,Z1200⟩,⟨(R u56 Z2033 56),Z7093,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u68 Z392 68),Z4534,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1409,Z5515,Z1409,Z1409⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7500 u64 64),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3463⟩,⟨⟨(R u44 Z575 44),(R Z4800 u8 8),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z7664,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3680⟩,⟨⟨Z980,Z4926,Z980,Z980⟩,⟨Z1824,Z6534,Z1824,Z1824⟩,⟨Z2768,Z7840,Z2768,Z2768⟩,(R Z4013 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4969,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z6887,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z239 65),Z4332,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),Z5245,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2138 44),Z7210,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3198⟩,⟨⟨Z489,Z4596,Z489,Z489⟩,⟨(R u84 Z1447 84),Z5587,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7523,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3536⟩,⟨⟨Z768,(R Z4829 u8 8),Z768,Z768⟩,⟨Z1650,Z6154,Z1650,Z1650⟩,⟨(R u113 Z2550 113),Z7720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4090 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1133,Z4991,Z1133,Z1133⟩,⟨Z1956,Z6971,Z1956,Z1956⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z297 u78 78),(R Z4390 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1329,Z5283,Z1329,Z1329⟩,⟨(R u44 Z2191 44),(R Z7271 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3293 127)⟩,⟨⟨Z528,Z4703,Z528,Z528⟩,⟨(R u93 Z1490 93),Z5711,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z7553,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3582⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4853 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,Z6286,Z1733,Z1733⟩,⟨(R u49 Z2591 49),(R Z7747 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4198,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,Z5015,Z1161,Z1161⟩,⟨Z1981,Z7039,Z1981,Z1981⟩,(R Z2996 u124 124)⟩,⟨⟨Z347,Z4470,Z347,Z347⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨(R u44 Z2244 44),Z7364,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3372⟩,⟨⟨Z557,(R Z4770 u8 8),Z557,Z557⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5781,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2475,Z7640,Z2475,Z2475⟩,Z3639⟩,⟨⟨Z934,(R (R Z4878 u8 8) u103 103),Z934,Z934⟩,⟨Z1789,Z6450,Z1789,Z1789⟩,⟨(R u113 Z2708 113),Z7789,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z4223 u103 103),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u56 Z1210 56),Z5049,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2044 56),(R Z7117 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u1 Z408 1),Z4547,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5532,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z7504,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4804 u8 8),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1581 93),Z6066,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z7686 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3686⟩,⟨⟨(R u84 Z1019 84),Z4930,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1832 44),Z6554,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2778,(R Z7847 u64 64),Z2778,Z2778⟩,(R (R Z4018 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4067,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,Z4973,Z1091,Z1091⟩,⟨Z1937,Z6912,Z1937,Z1937⟩,(R u56 Z2853 56)⟩,⟨⟨(R u14 Z264 14),(R Z4340 u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1293 93),Z5259,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z7235,Z2156,Z2156⟩,(R Z3207 u125 125)⟩,⟨⟨Z505,(R Z4627 u103 103),Z505,Z505⟩,⟨(R u84 Z1456 84),(R Z5627 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7534,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3542⟩,⟨⟨(R Z774 u80 80),(R Z4833 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1657 u80 80),Z6194,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2554 113),Z7725,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4096,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z4997,Z1141,Z1141⟩,⟨Z1963,(R Z6981 u64 64),Z1963,Z1963⟩,(R u60 Z2959 60)⟩,⟨⟨Z320,Z4415,Z320,Z320⟩,⟨Z1343,Z5293,Z1343,Z1343⟩,⟨Z2209,(R Z7291 u64 64),Z2209,Z2209⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z537,(R Z4737 u8 8),Z537,Z537⟩,⟨(R u93 Z1496 93),Z5720,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),Z7558,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3594⟩,⟨⟨Z883,(R (R Z4860 u8 8) u103 103),Z883,Z883⟩,⟨Z1749,Z6366,Z1749,Z1749⟩,⟨(R u113 Z2612 113),(R Z7762 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4203,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,Z5022,Z1174,Z1174⟩,⟨Z1996,Z7084,Z1996,Z1996⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z351 u103 103),Z4518,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1384,Z5464,Z1384,Z1384⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7390,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3405⟩,⟨⟨Z562,(R Z4774 u8 8),Z562,Z562⟩,⟨(R u93 Z1531 93),(R Z5823 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7646,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3645⟩,⟨⟨(R Z957 u20 20),(R Z4887 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1814 u103 103),Z6470,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2720 113),Z7808,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4234,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1229,Z5216,Z1229,Z1229⟩,⟨Z2071,Z7146,Z2071,Z2071⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u65 Z441 65),(R Z4559 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z5537,Z1419,Z1419⟩,⟨(R u45 Z2309 45),Z7509,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3496⟩,⟨⟨(R u68 Z605 68),(R Z4808 u8 8),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1591 93),Z6086,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z7692,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z4952,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u68 Z1851 68),Z6582,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2782 u120 120),(R Z4024 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R u68 Z1034 68) 84),(R Z4958 u103 103),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u68 Z1863 68),Z6614,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2787⟩,⟨⟨Z194,Z4314,Z194,Z194⟩,⟨(R u84 Z1238 84),(R Z5227 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2083,Z7202,Z2083,Z2083⟩,Z3158⟩,⟨⟨(R u14 Z465 14),Z4572,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1429 60),(R Z5559 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2317 109),Z7514,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3505⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4818 u8 8) u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z7700,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4078,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨Z1947,Z6950,Z1947,Z1947⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z285,Z4364,Z285,Z285⟩,⟨Z1315,Z5266,Z1315,Z1315⟩,⟨(R Z2183 u108 108),Z7244,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z510 u78 78),Z4656,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1481 29),(R Z5664 u103 103),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7540,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3566⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4842 u8 8),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6222,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z7738,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z5005,Z1146,Z1146⟩,⟨Z1970,(R Z7008 u64 64),Z1970,Z1970⟩,Z2989⟩,⟨⟨Z328,(R Z4438 u103 103),Z328,Z328⟩,⟨Z1355,Z5422,Z1355,Z1355⟩,⟨Z2235,Z7311,Z2235,Z2235⟩,Z3328⟩,⟨⟨Z545,(R Z4742 u8 8),Z545,Z545⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5741,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2412 109),(R Z7587 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3616⟩,⟨⟨(R u84 Z920 84),(R (R Z4868 u8 8) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1761,Z6402,Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z7773,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4212,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1196,(R Z5031 u103 103),Z1196,Z1196⟩,⟨Z2030,Z7090,Z2030,Z2030⟩,(R u127 Z3043 127)⟩,⟨⟨(R u68 Z386 68),Z4526,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1406,(R Z5486 u103 103),Z1406,Z1406⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7495,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3456⟩,⟨⟨(R u44 Z569 44),(R Z4779 u8 8),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1554 29),Z6030,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z7656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩,⟨⟨(R u84 Z969 84),Z4923,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1820 44),(R Z6490 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2749 56),(R Z7816 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z4964,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z6674,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z227 65),Z4326,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1251 u120 120),Z5237,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2122 109),Z7206,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3183⟩,⟨⟨(R u14 Z476 14),(R Z4591 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1442,Z5570,Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z7520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3531⟩,⟨⟨(R u16 Z729 16),(R Z4824 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1643,Z6138,Z1643,Z1643⟩,⟨(R u49 Z2531 49),Z7707,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,Z4985,Z1119,Z1119⟩,⟨Z1951,(R Z6958 u64 64),Z1951,Z1951⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z294 u78 78),Z4386,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1323,Z5275,Z1323,Z1323⟩,⟨Z2187,Z7262,Z2187,Z2187⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z518,Z4676,Z518,Z518⟩,⟨(R u93 Z1486 93),Z5693,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z7544,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3575⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4850 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6258,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z7743,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,Z5012,Z1154,Z1154⟩,⟨Z1974,Z7029,Z1974,Z1974⟩,(R Z2993 u124 124)⟩,⟨⟨Z334,Z4451,Z334,Z334⟩,⟨Z1359,Z5429,Z1359,Z1359⟩,⟨(R Z2239 u108 108),Z7318,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3337⟩,⟨⟨Z551,(R Z4746 u8 8),Z551,Z551⟩,⟨(R u29 Z1507 29),(R Z5763 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z7635,Z2435,Z2435⟩,Z3632⟩,⟨⟨Z926,(R Z4874 u8 8),Z926,Z926⟩,⟨Z1770,Z6430,Z1770,Z1770⟩,⟨(R u84 Z2664 84),Z7785,(R u84 Z2664 84),(R u84 Z2664 84)⟩,(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4219,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1201,Z5040,Z1201,Z1201⟩,⟨(R u56 Z2036 56),(R Z7094 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u68 Z398 68),Z4535,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1410,Z5516,Z1410,Z1410⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7501,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3465⟩,⟨⟨(R u16 Z577 16),(R Z4801 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1565 29),Z6054,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z7666 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3682⟩,⟨⟨Z988,Z4927,Z988,Z988⟩,⟨(R u44 Z1826 44),Z6538,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2769,(R Z7841 u64 64),Z2769,Z2769⟩,(R Z4014 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4970,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,(R u56 Z2847 56)⟩,⟨⟨Z244,Z4334,Z244,Z244⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,Z7212,Z2145,Z2145⟩,Z3199⟩,⟨⟨Z495,Z4603,Z495,Z495⟩,⟨(R u84 Z1450 84),Z5593,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2329,Z7525,Z2329,Z2329⟩,Z3538⟩,⟨⟨(R Z771 u80 80),(R (R Z4830 u8 8) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1653 u80 80),Z6158,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2551 113),Z7721,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4091 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1134,Z4992,Z1134,Z1134⟩,⟨Z1957,Z6973,Z1957,Z1957⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z298 u78 78),(R Z4392 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1330,(R Z5285 u103 103),Z1330,Z1330⟩,⟨(R u44 Z2197 44),Z7284,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3294 127)⟩,⟨⟨Z531,Z4704,Z531,Z531⟩,⟨(R u93 Z1491 93),Z5712,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u78 78),Z7554,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4854 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z6350,Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R Z7758 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4199,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1167,Z5016,Z1167,Z1167⟩,⟨Z1983,Z7054,Z1983,Z1983⟩,Z2997⟩,⟨⟨(R Z348 u103 103),Z4495,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1380,Z5449,Z1380,Z1380⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7371,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3375⟩,⟨⟨Z559,(R Z4771 u8 8),Z559,Z559⟩,⟨(R u93 Z1527 93),(R Z5791 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7642 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3641⟩,⟨⟨Z936,(R (R Z4881 u8 8) u103 103),Z936,Z936⟩,⟨Z1791,Z6454,Z1791,Z1791⟩,⟨(R u113 Z2713 113),(R Z7790 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4226,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u56 Z1216 56),Z5211,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2052 u8 8),(R Z7127 u64 64),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R Z429 u13 13),Z4555,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1414,(R Z5534 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z7506,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3491⟩,⟨⟨(R u68 Z593 68),(R (R Z4805 u8 8) u103 103),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1582 93),Z6070,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z7688,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z4931,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u44 Z1835 44),Z6558,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2779,(R (R Z4019 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z4974,Z1095,Z1095⟩,⟨Z1940,Z6914,Z1940,Z1940⟩,(R u56 Z2856 56)⟩,⟨⟨(R u14 Z267 14),Z4350,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1304,(R Z5260 u103 103),Z1304,Z1304⟩,⟨Z2161,(R Z7237 u64 64),Z2161,Z2161⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z506 u78 78),(R Z4631 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1462 u124 124),Z5633,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2334 45),Z7535,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3543⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4836 u8 8),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R Z1658 u80 80),Z6198,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2555 113),(R Z7726 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4098,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,Z5000,Z1142,Z1142⟩,⟨Z1964,Z6987,Z1964,Z1964⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z321 u8 8),Z4422,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,Z5296,Z1348,Z1348⟩,⟨Z2215,Z7307,Z2215,Z2215⟩,Z3317⟩,⟨⟨Z539,(R Z4738 u8 8),Z539,Z539⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5727 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2395 45),Z7559,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3596⟩,⟨⟨(R Z904 u20 20),(R Z4861 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1751,Z6378,Z1751,Z1751⟩,⟨(R u113 Z2613 113),(R Z7767 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4206,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1177,Z5023,Z1177,Z1177⟩,⟨Z1998,Z7085,Z1998,Z1998⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z352 u103 103),Z4519,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1385,Z5467,Z1385,Z1385⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7489,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3417⟩,⟨⟨Z563,(R Z4775 u8 8),Z563,Z563⟩,⟨(R u93 Z1533 93),(R Z5830 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7651 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3647⟩,⟨⟨(R Z959 u20 20),(R Z4889 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,Z6474,Z1815,Z1815⟩,⟨(R u113 Z2726 113),Z7809,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4235,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1230,Z5217,Z1230,Z1230⟩,⟨Z2074,(R Z7151 u64 64),Z2074,Z2074⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4560 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),(R Z5543 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7510,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3498⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4811 u8 8),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6090,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2519 113),Z7694,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4953,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u68 Z1854 68),Z6586,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2783 u120 120),(R Z4026 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4032 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z4959,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R Z1865 u108 108),Z6654,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2797 56)⟩,⟨⟨(R u1 Z195 1),Z4316,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1239 84),Z5228,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2084 45),Z7203,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 Z471 14),Z4583,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1432 60),(R Z5560 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2318 109),Z7516,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3506⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4819 u8 8),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u16 Z1612 16),Z6122,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2528 49),Z7702,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,Z4982,Z1111,Z1111⟩,⟨Z1948,Z6951,Z1948,Z1948⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z286,Z4378,Z286,Z286⟩,⟨Z1316,(R Z5269 u103 103),Z1316,Z1316⟩,⟨(R Z2184 u108 108),Z7245,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z511 u78 78),Z4666,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5667,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7541,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3570⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4843 u8 8),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6238,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7739,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1147,Z5006,Z1147,Z1147⟩,⟨Z1971,Z7010,Z1971,Z1971⟩,Z2990⟩,⟨⟨Z329,Z4442,Z329,Z329⟩,⟨Z1356,(R Z5423 u103 103),Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z7312,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3331⟩,⟨⟨Z547,(R (R Z4743 u8 8) u103 103),Z547,Z547⟩,⟨(R u29 Z1504 29),Z5745,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7607,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3617⟩,⟨⟨(R u84 Z921 84),(R Z4869 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1762,Z6410,Z1762,Z1762⟩,⟨Z2628,Z7774,Z2628,Z2628⟩,(R Z3975 u8 8)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4214,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1198,(R Z5034 u103 103),Z1198,Z1198⟩,⟨Z2031,Z7091,Z2031,Z2031⟩,(R u127 Z3044 127)⟩,⟨⟨Z389,Z4527,Z389,Z389⟩,⟨Z1407,Z5501,Z1407,Z1407⟩,⟨(R u44 Z2257 44),Z7497,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3460⟩,⟨⟨(R u16 Z571 16),(R Z4782 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1555 29),Z6034,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z7661,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩,⟨⟨(R u84 Z971 84),Z4924,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1821,Z6494,Z1821,Z1821⟩,⟨(R u56 Z2750 56),Z7834,(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),Z4966,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),Z6682,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z232 65),Z4328,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5240,Z1254,Z1254⟩,⟨Z2133,Z7207,Z2133,Z2133⟩,Z3195⟩,⟨⟨(R u14 Z478 14),(R Z4592 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u84 Z1444 84),Z5572,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2324 109),(R Z7521 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3533⟩,⟨⟨(R Z750 u13 13),(R Z4827 u8 8),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1645,Z6146,Z1645,Z1645⟩,⟨(R u49 Z2532 49),Z7709,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z4986,Z1125,Z1125⟩,⟨Z1953,Z6968,Z1953,Z1953⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z295 u78 78),Z4387,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1327,Z5278,Z1327,Z1327⟩,⟨(R Z2188 u108 108),Z7267,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z519,Z4687,Z519,Z519⟩,⟨(R u93 Z1487 93),Z5708,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R Z7545 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4851 u8 8) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6274,Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z7744,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4195,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z5013 u103 103),Z1155,Z1155⟩,⟨Z1975,(R Z7030 u64 64),Z1975,Z1975⟩,(R Z2994 u124 124)⟩,⟨⟨Z340,Z4452,Z340,Z340⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R Z2240 u108 108),(R Z7319 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3339⟩,⟨⟨Z555,(R Z4749 u8 8),Z555,Z555⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5769,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7638,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3633⟩,⟨⟨Z927,(R (R Z4876 u8 8) u103 103),Z927,Z927⟩,⟨Z1771,Z6434,Z1771,Z1771⟩,⟨(R u84 Z2670 84),(R Z7786 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4220,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1203,Z5042,Z1203,Z1203⟩,⟨(R u56 Z2038 56),Z7108,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z403 u80 80),Z4536,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1411,Z5522,Z1411,Z1411⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7502,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3470⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z4802 u8 8),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1567 29),Z6058,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z7679,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3683⟩,⟨⟨(R u84 Z1017 84),Z4928,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1829 44),Z6546,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2770,Z7844,Z2770,Z2770⟩,(R Z4015 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z4971 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1931,(R Z6900 u64 64),Z1931,Z1931⟩,(R u56 Z2850 56)⟩,⟨⟨Z247,Z4336,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2150 44),Z7224,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3205 u125 125)⟩,⟨⟨Z500,Z4614,Z500,Z500⟩,⟨Z1451,Z5603,Z1451,Z1451⟩,⟨(R u45 Z2331 45),Z7531,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3539⟩,⟨⟨(R Z772 u80 80),(R Z4831 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z6178,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2552 113),Z7723,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4094,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,Z4993,Z1137,Z1137⟩,⟨Z1960,Z6974,Z1960,Z1960⟩,Z2946⟩,⟨⟨(R Z299 u78 78),Z4403,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1337,(R Z5286 u103 103),Z1337,Z1337⟩,⟨(R u44 Z2198 44),Z7285,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u127 Z3300 127)⟩,⟨⟨Z534,(R Z4734 u8 8),Z534,Z534⟩,⟨(R u93 Z1493 93),Z5715,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z7555,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4857 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z6354,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z7760,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4200,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1170,Z5019,Z1170,Z1170⟩,⟨Z1984,Z7082,Z1984,Z1984⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z349 u103 103),Z4496,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1381,Z5455,Z1381,Z1381⟩,⟨(R u44 Z2246 44),Z7372,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3378⟩,⟨⟨Z560,(R Z4772 u8 8),Z560,Z560⟩,⟨(R u93 Z1528 93),(R Z5794 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7643,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3642⟩,⟨⟨Z953,(R Z4883 u8 8),Z953,Z953⟩,⟨Z1799,Z6458,Z1799,Z1799⟩,⟨(R u113 Z2714 113),Z7794,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4227,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5213,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2067,Z7137,Z2067,Z2067⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u65 Z434 65),Z4556,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z5535,Z1416,Z1416⟩,⟨(R u45 Z2300 45),Z7507,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3493⟩,⟨⟨Z594,(R Z4806 u8 8),Z594,Z594⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6078,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2516 113),Z7689,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3691⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z4932,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u68 Z1848 68),Z6570,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2780,(R (R Z4020 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,Z4977,Z1096,Z1096⟩,⟨Z1943,Z6918,Z1943,Z1943⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z270 u8 8),Z4351,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨Z2170,Z7239,Z2170,Z2170⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z507 u78 78),(R Z4643 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1473 29),Z5638,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z7536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3547⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4838 u8 8),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6202,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z7730,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,Z5002,Z1143,Z1143⟩,⟨Z1966,Z6993,Z1966,Z1966⟩,Z2965⟩,⟨⟨(R Z322 u8 8),Z4426,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1349,Z5298,Z1349,Z1349⟩,⟨Z2229,Z7308,Z2229,Z2229⟩,Z3319⟩,⟨⟨Z542,(R Z4739 u8 8),Z542,Z542⟩,⟨Z1500,Z5733,Z1500,Z1500⟩,⟨(R u45 Z2397 45),(R Z7560 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3613⟩,⟨⟨(R Z905 u20 20),(R Z4862 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1755,Z6382,Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z7770,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4207,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,Z5024,Z1184,Z1184⟩,⟨Z1999,Z7086,Z1999,Z1999⟩,(R u127 Z3037 127)⟩,⟨⟨(R u68 Z380 68),Z4520,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨(R u44 Z2251 44),Z7490,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3427⟩,⟨⟨Z564,(R (R Z4776 u8 8) u103 103),Z564,Z564⟩,⟨(R u93 Z1535 93),Z5838,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z7652,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3649⟩,⟨⟨(R Z960 u20 20),(R Z4892 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),Z6478,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2731 u125 125),Z7810,(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4236,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R u84 Z1232 84),Z5220,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7163,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z447 65),Z4564,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1423 60),Z5546,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2313 109),(R Z7511 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4815 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z6094,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z7696 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩,⟨⟨(R u84 Z1030 84),Z4955,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1856,Z6590,Z1856,Z1856⟩,(R Z2784 u120 120),(R Z4027 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1037 84),Z4960,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1871,Z6658,Z1871,Z1871⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1241,Z5230,Z1241,Z1241⟩,⟨(R u109 Z2110 109),Z7204,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u14 Z472 14),Z4584,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1434 u20 20),(R Z5561 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2319 109),Z7517,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3527⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4820 u8 8),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u16 Z1623 16),Z6130,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2529 49),(R Z7704 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z4983 u103 103),Z1114,Z1114⟩,⟨Z1949,Z6953,Z1949,Z1949⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z289,Z4382,Z289,Z289⟩,⟨Z1321,Z5271,Z1321,Z1321⟩,⟨(R Z2185 u108 108),Z7246,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3255 127)⟩,⟨⟨Z512,Z4667,Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z5682 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z7542,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3572⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4844 u8 8),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7740 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4115,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨Z1972,Z7011,Z1972,Z1972⟩,Z2991⟩,⟨⟨Z331,Z4444,Z331,Z331⟩,⟨Z1357,Z5424,Z1357,Z1357⟩,⟨(R Z2237 u108 108),Z7314,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3333⟩,⟨⟨Z548,(R Z4744 u8 8),Z548,Z548⟩,⟨(R u29 Z1505 29),(R Z5753 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R Z7611 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3619⟩,⟨⟨(R u84 Z922 84),(R Z4870 u8 8),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1763,Z6418,Z1763,Z1763⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7775 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4215,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1199,Z5036,Z1199,Z1199⟩,⟨Z2032,Z7092,Z2032,Z2032⟩,(R Z3049 u124 124)⟩,⟨⟨(R u68 Z391 68),Z4531,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1408,Z5510,Z1408,Z1408⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7499,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3462⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4799 u8 8),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1556 29),Z6046,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z7662,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3679⟩,⟨⟨Z979,Z4925,Z979,Z979⟩,⟨(R u44 Z1823 44),Z6514,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2754,Z7835,Z2754,Z2754⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),Z4968,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1917 109),(R Z6686 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 Z2844 56)⟩,⟨⟨(R u65 Z233 65),Z4330,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z5242,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z7209,Z2136,Z2136⟩,Z3196⟩,⟨⟨Z483,Z4595,Z483,Z483⟩,⟨Z1445,Z5579,Z1445,Z1445⟩,⟨(R u109 Z2326 109),Z7522,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3534⟩,⟨⟨Z767,(R Z4828 u8 8),Z767,Z767⟩,⟨Z1647,Z6150,Z1647,Z1647⟩,⟨(R u113 Z2549 113),(R Z7711 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4088,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1131,Z4989,Z1131,Z1131⟩,⟨Z1954,(R Z6970 u64 64),Z1954,Z1954⟩,(R u113 Z2933 113)⟩,⟨⟨Z296,Z4388,Z296,Z296⟩,⟨Z1328,Z5280,Z1328,Z1328⟩,⟨Z2189,Z7269,Z2189,Z2189⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z522,Z4702,Z522,Z522⟩,⟨(R u93 Z1489 93),(R Z5709 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),Z7552,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3579⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4852 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6278,Z1723,Z1723⟩,⟨(R u49 Z2590 49),Z7745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4196,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z5014,Z1158,Z1158⟩,⟨Z1976,(R Z7035 u64 64),Z1976,Z1976⟩,(R Z2995 u124 124)⟩,⟨⟨Z343,Z4462,Z343,Z343⟩,⟨Z1368,Z5436,Z1368,Z1368⟩,⟨Z2241,Z7362,Z2241,Z2241⟩,Z3341⟩,⟨⟨Z556,(R Z4769 u8 8),Z556,Z556⟩,⟨(R u29 Z1509 29),Z5774,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2469,Z7639,Z2469,Z2469⟩,Z3635⟩,⟨⟨Z928,(R (R Z4877 u8 8) u103 103),Z928,Z928⟩,⟨Z1788,Z6438,Z1788,Z1788⟩,⟨(R (R Z2675 u120 120) u124 124),Z7788,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4222 u103 103),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u56 Z1205 56),Z5045,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2042 56),Z7109,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z406,Z4546,Z406,Z406⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R u44 Z2264 44),Z7503,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3488⟩,⟨⟨(R u44 Z581 44),(R Z4803 u8 8),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1580 93),Z6062,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z7680,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4929 u103 103),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1830,Z6550,Z1830,Z1830⟩,⟨Z2777,Z7846,Z2777,Z2777⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4066,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4972,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z6903,Z1936,Z1936⟩,(R u56 Z2852 56)⟩,⟨⟨(R u14 Z255 14),(R Z4338 u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1292 93),Z5258,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2151 44),Z7230,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3206 u125 125)⟩,⟨⟨Z501,(R Z4623 u103 103),Z501,Z501⟩,⟨(R u84 Z1453 84),Z5612,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2332 45),Z7533,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3540⟩,⟨⟨(R Z773 u80 80),(R Z4832 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1656 u80 80),Z6186,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2553 113),Z7724,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4095,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z4994 u103 103),Z1140,Z1140⟩,⟨Z1962,Z6979,Z1962,Z1962⟩,(R u60 Z2958 60)⟩,⟨⟨Z300,Z4404,Z300,Z300⟩,⟨Z1342,(R Z5287 u103 103),Z1342,Z1342⟩,⟨(R u44 Z2199 44),(R Z7286 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3306⟩,⟨⟨Z536,(R Z4736 u8 8),Z536,Z536⟩,⟨(R u93 Z1494 93),(R Z5717 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R Z7556 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4859 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z6362,Z1737,Z1737⟩,⟨(R u113 Z2604 113),Z7761,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4202,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,(R Z5021 u103 103),Z1172,Z1172⟩,⟨Z1987,Z7083,Z1987,Z1987⟩,Z2999⟩,⟨⟨(R Z350 u103 103),Z4515,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1383,Z5459,Z1383,Z1383⟩,⟨(R u44 Z2247 44),Z7375,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3385⟩,⟨⟨Z561,(R Z4773 u8 8),Z561,Z561⟩,⟨(R u93 Z1530 93),Z5809,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),Z7644,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3644⟩,⟨⟨Z954,(R Z4884 u8 8),Z954,Z954⟩,⟨(R Z1813 u103 103),Z6462,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2719 113),Z7805,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4230,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u84 Z1228 84),Z5215,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2069,Z7139,Z2069,Z2069⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u65 Z440 65),(R Z4558 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),Z5536,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2307 45),Z7508,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3495⟩,⟨⟨(R u68 Z599 68),(R Z4807 u8 8),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1590 93),Z6082,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z7691,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4935,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1850,Z6578,Z1850,Z1850⟩,(R Z2781 u120 120),(R Z4023 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4074,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,Z4979,Z1101,Z1101⟩,⟨Z1945,Z6948,Z1945,Z1945⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z276,Z4352,Z276,Z276⟩,⟨Z1309,Z5262,Z1309,Z1309⟩,⟨Z2179,Z7242,Z2179,Z2179⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z508 u78 78),Z4651,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1474 29),Z5645,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7537,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3563⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4839 u8 8),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6210,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z7733,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,Z5003,Z1144,Z1144⟩,⟨Z1967,Z7004,Z1967,Z1967⟩,Z2978⟩,⟨⟨(R Z323 u8 8),Z4430,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1353,Z5301,Z1353,Z1353⟩,⟨Z2230,Z7309,Z2230,Z2230⟩,Z3320⟩,⟨⟨Z543,(R Z4740 u8 8),Z543,Z543⟩,⟨(R u29 Z1501 29),Z5736,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z7565 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3614⟩,⟨⟨(R Z906 u20 20),(R Z4863 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1756,Z6386,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z7771,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4210,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,Z5027,Z1190,Z1190⟩,⟨Z2000,Z7087,Z2000,Z2000⟩,(R u127 Z3038 127)⟩,⟨⟨Z382,(R Z4522 u103 103),Z382,Z382⟩,⟨Z1396,Z5476,Z1396,Z1396⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7492,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3452⟩,⟨⟨Z565,(R Z4777 u8 8),Z565,Z565⟩,⟨(R Z1552 u78 78),Z5845,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2505 49),Z7654,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩,⟨⟨(R u84 Z967 84),(R Z4896 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,Z6482,Z1818,Z1818⟩,⟨Z2734,(R Z7811 u64 64),Z2734,Z2734⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4246,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u84 Z1233 84),Z5222,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7165,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u65 Z452 65),Z4567,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,Z5552,Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z7512,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4816 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6106,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2522,Z7697,Z2522,Z2522⟩,Z3722⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4956,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u68 Z1857 68),Z6606,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2785,(R Z4028 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24263 ok24263)
