import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s24074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 1279038238836817932) (lf 1130531058946473992) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231151792) (lf 135253084520516) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 6778560549)) (node (node (lf 13624254603) (lf 7084360455804573614104) (lf 13624254603) (lf 13624254603)) (node (lf 10920940892388130586632) (lf 1130511270421233712) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 44535388921925) (lf 7986913395)) (node (node (lf 9346855575561) (lf 7822194193255813709854) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719377) (lf 7231862342004387381256) (lf 3288719377) (lf 3288719377)) (lf 134704470204565) (lf 3293443)) (node (node (lf 1237015) (lf 1425454) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 90169885884436) (lf 3825655833) (lf 3825655833)) (lf 2056415) (lf 3195205))) (node (node (node (lf 4630618117) (lf 6641539514444890226704) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459926) (lf 1130511268139532302) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369543813) (lf 140753058660456) (lf 15369543813) (lf 15369543813)) (lf 7449927751)) (node (node (lf 86321394720907) (lf 116558433779736) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390292621) (lf 1130512371275055172) (lf 97318390292621) (lf 97318390292621)) (lf 8707854109071898083468) (lf 134706483601589)) (node (node (lf 114908697059469) (lf 105563719991326) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691421747) (lf 1044909887320424456) (lf 3691421747) (lf 3691421747)) (lf 103367511432038939215052822) (lf 3408145)) (node (node (lf 100615582834823) (lf 117659824472116) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 118757322850326) (lf 1564851) (lf 1564851)) (lf 6510338135) (lf 3424597))) (node (node (node (lf 4764803079) (lf 6715425569931664982032) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 1130533258909286422) (lf 1368103) (lf 1368103)) (node (lf 14027382981) (lf 8560081973902582349860) (lf 14027382981) (lf 14027382981)) (lf 1908965)) (node (node (lf 6346382602072256233604) (lf 94568469331996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1130534362313244752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 184724396580940) (lf 1112522164304265398)) (node (node (lf 14161207443) (lf 7822239236948668891180) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 108861046964236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 48934106603545) (lf 3408159)) (node (node (lf 1253401) (lf 7822338327135587500096) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 130852890460196) (lf 12953559213) (lf 12953559213)) (lf 12987084341976450662480) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 7084252369413516525592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288653833) (lf 16846258284) (lf 3288653833) (lf 3288653833)) (node (lf 14564335753) (lf 9445777892120896274470) (lf 14564335753) (lf 14564335753)) (lf 13429720636300764741676)) (node (node (lf 9731956875) (lf 7822284264148849655836) (lf 9731956875) (lf 9731956875)) (node (lf 131404458762415) (lf 90169080578056) (lf 131404458762415) (lf 131404458762415)) (lf 14295916691) (lf 2056427)) (node (node (lf 117110136283283) (lf 7084369475098456277038) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 90169483231246) (lf 100617327796375) (lf 100617327796375)) (lf 1777877) (lf 3391797)) (node (node (lf 119307280507029) (lf 117661971955796) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575607) (lf 118759067680816) (lf 12953575607) (lf 12953575607)) (lf 1594336947366314084) (lf 3285391)))) (node (node (node (node (lf 1161938600137375748) (lf 7084234350616960499728) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 846763051944411276) (lf 1130538755527983112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906352) (lf 140750776959046) (lf 140750441906352) (lf 140750441906352)) (lf 15638241445)) (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 1130531061630828592) (lf 15772000427) (lf 15772000427)) (lf 59928820162629) (lf 16443662547)) (node (node (lf 44531361898505) (lf 7822203200455068467230) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 9445471630853560107016) (lf 35737416605713) (lf 35737416605713)) (lf 9002984002601856041108) (lf 3514795)) (node (node (lf 47832447000599) (lf 7527136372163099492404) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 107762072190996) (lf 4362543129) (lf 4362543129)) (lf 1728667) (lf 3211591))) (node (node (node (lf 10000343173) (lf 7822131135164449013776) (lf 10000343173) (lf 10000343173)) (node (lf 3557138469) (lf 1130494775867523092) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 140753461313646) (lf 1630279) (lf 1630279)) (lf 16577798375)) (node (node (lf 112710479093899) (lf 1245208) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318390243469) (lf 1130533261996294212) (lf 97318390243469) (lf 97318390243469)) (lf 16040681671) (lf 134705544077493)) (node (node (lf 114910844559497) (lf 116558836432926) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282405043) (lf 7969885227341442498568) (lf 12282405043) (lf 12282405043)) (lf 122610110881943) (lf 3162391)) (node (node (lf 118208171532435) (lf 7896071254737473241142) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 972859988790149142) (lf 2056371) (lf 2056371)) (lf 6376054815) (lf 3490135))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 16845668388) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564335815) (lf 1098968476816965668) (lf 14564335815) (lf 14564335815)) (lf 16040960235)) (node (node (lf 7527046286980775231620) (lf 7895990175650529263644) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 1130534362850115672) (lf 61026184060943) (lf 61026184060943)) (lf 15101206733) (lf 17249001705)) (node (node (lf 46731190509587) (lf 7896071249239915102252) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 129751768203276) (lf 134702322458773) (lf 134702322458773)) (lf 1549291054346977304) (lf 3522847)) (node (node (lf 48929945346057) (lf 7896161332227578953792) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 96768163708966) (lf 12684992669) (lf 12684992669)) (lf 1585337444088873040) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 7895918115857467949080) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046750217) (lf 16846340214) (lf 7046750217) (lf 7046750217)) (node (lf 972891882010476680) (lf 1153049056546455608) (lf 972891882010476680) (lf 972891882010476680)) (lf 130307833233612)) (node (node (lf 96217938927759) (lf 7896125283639350624284) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 107761266884616) (lf 131404458745999) (lf 131404458745999)) (lf 1089988771796639890) (lf 1720439936224313406)) (node (node (lf 99516071190661) (lf 100067235512366) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322663) (lf 114358739402766) (lf 135802505322663) (lf 135802505322663)) (lf 15101272217) (lf 3359035)) (node (node (lf 118757524684948) (lf 1835104) (lf 118757524684948) (lf 118757524684948)) (node (lf 12819292319) (lf 140749300564016) (lf 12819292319) (lf 12819292319)) (lf 1925351) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 6346382602065745772560) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 1130500272888872972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221260487196741) (lf 135253889826896) (lf 1459221260487196741) (lf 1459221260487196741)) (lf 16443547845)) (node (node (lf 24740957921293) (lf 7527136356769936703512) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 138001997414456) (lf 26941055082509) (lf 26941055082509)) (lf 114912724033677) (lf 9224480056519836713138)) (node (node (lf 44533509398541) (lf 7527082316872943042590) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751783057) (lf 7969741112153366380552) (lf 106114751783057) (lf 106114751783057)) (lf 65426915254355) (lf 3211529)) (node (node (lf 84023517438318590189256710) (lf 105565196386356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516139) (lf 135249863294996) (lf 516139) (lf 516139)) (lf 15101305045) (lf 3342663))) (node (node (node (lf 11074117765) (lf 7822194185559232315408) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 1130522263658627092) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229559387742214) (lf 6494001601647080685604) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16040911047)) (node (node (lf 112709673787525) (lf 7895918118056491204636) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884133) (lf 1130517868967493702) (lf 130304812884133) (lf 130304812884133)) (lf 1071978771065159878) (lf 7986798679)) (node (node (lf 936845489248256136) (lf 7084333445201925619756) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308953267) (lf 9445777875628221857800) (lf 16308953267) (lf 16308953267)) (lf 9076798002144061571270) (lf 3424537)) (node (node (lf 118209782210711) (lf 112162400469046) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 96768029491236) (lf 1548349) (lf 1548349)) (lf 15101321375) (lf 3391835))) (node (node (node (lf 10134560903) (lf 105562780467216) (lf 10134560903) (lf 10134560903)) (node (lf 126455515504774) (lf 2056248) (lf 126455515504774) (lf 126455515504774)) (node (lf 15637995657) (lf 882796790993584166) (lf 15637995657) (lf 15637995657)) (lf 9224444023324234301610)) (node (node (lf 17043571204103) (lf 7084360458003596869660) (lf 17043571204103) (lf 17043571204103)) (node (lf 91277957880799342247591950) (lf 1130537662458789992) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 15101206673) (lf 17248887001)) (node (node (lf 29139004465157) (lf 112161729380396) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098977826827436180) (lf 7231871351402665394188) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14564384981) (lf 3457321)) (node (node (lf 48932092846101) (lf 8265105220901695832128) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 118758396592166) (lf 4362592287) (lf 4362592287)) (lf 1153045214564942032) (lf 3260777))) (node (node (node (lf 9731907717) (lf 94568200896536) (lf 9731907717) (lf 9731907717)) (node (lf 3825508361) (lf 137999849816102) (lf 3825508361) (lf 3825508361)) (lf 1663051) (lf 130307430383788)) (node (node (lf 10671480971) (lf 116558702215196) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715651726) (lf 127552476479496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 64327403610133) (lf 17248813248)) (node (node (lf 117108525670533) (lf 105564793733166) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161174) (lf 140747018862606) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1558297153620230170) (lf 3375425)) (node (node (lf 237595) (lf 10402988040) (lf 237595) (lf 237595)) (node (lf 11806208975238779568176) (lf 15570108472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1876069) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 1130522263121756172) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14295867589) (lf 135254426697816) (lf 14295867589) (lf 14295867589)) (lf 7449944167)) (node (node (lf 42333143932933) (lf 105563317338136) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421184014633310388236) (lf 138004547862584) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 8117504253868195217548) (lf 13724904574675183108148)) (node (node (lf 10035389090457605750792) (lf 100066161770526) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 864788446912544912) (lf 792708304966385672) (lf 864788446912544912) (lf 864788446912544912)) (lf 65426781003799) (lf 3244301)) (node (node (lf 118207768879251) (lf 7896161325630509187124) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 90170020102166) (lf 1548467) (lf 1548467)) (lf 14832803997) (lf 3211601))) (node (node (node (lf 13221798021) (lf 7084333429808762830864) (lf 13221798021) (lf 13221798021)) (node (lf 125356406571173) (lf 1130500273559961622) (lf 125356406571173) (lf 125356406571173)) (node (lf 1630343) (lf 8560036937906308562980) (lf 1630343) (lf 1630343)) (lf 15503777959)) (node (node (lf 95118293049477) (lf 6641602571436743295004) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 1130537660177088582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1071978771065127054) (lf 16577880247)) (node (node (lf 10134659219) (lf 7084360466799689891884) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864371) (lf 90169349013516) (lf 64325255864371) (lf 64325255864371)) (lf 9076798002144061472918) (lf 3473693)) (node (node (lf 7896026205551489900690) (lf 116560447045686) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 114360215797796) (lf 4094074925) (lf 4094074925)) (lf 1843297) (lf 3408225))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (node (lf 3825524773) (lf 16846028880) (lf 3825524773) (lf 3825524773)) (node (lf 15638143173) (lf 1098969576328593446) (lf 15638143173) (lf 15638143173)) (lf 1639370194860933196)) (node (node (lf 9961448974183116652550) (lf 7084369465202851627036) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221931) (lf 76974940848136) (lf 131403519221931) (lf 131403519221931)) (lf 5839167571) (lf 135256306680024)) (node (node (lf 99516071190675) (lf 117659287601196) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 882782497342423052) (lf 65424767508503) (lf 65424767508503)) (lf 14564384921) (lf 3457325)) (node (node (lf 10330573028832560988180) (lf 116561923440716) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516151) (lf 140748629475366) (lf 516151) (lf 516151)) (lf 876645) (lf 3244397))) (node (node (node (lf 1138699) (lf 7895990173451506008088) (lf 1138699) (lf 1138699)) (node (lf 7046897713) (lf 1130531060959739942) (lf 7046897713) (lf 7046897713)) (lf 13758980235) (lf 1648378493627318318)) (node (node (lf 11745222791) (lf 1277980) (lf 11745222791) (lf 11745222791)) (node (lf 3288719405) (lf 140746616209416) (lf 3288719405) (lf 3288719405)) (lf 12544308436063486623764) (lf 3219847)) (node (node (lf 7822230220957885309074) (lf 116559910174766) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825655861) (lf 882783596854050830) (lf 3825655861) (lf 3825655861)) (lf 2056413) (lf 3506497)) (node (node (lf 1269907) (lf 1130511267736879112) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705568816) (lf 114362363281476) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7047258149) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 1279055281468424212) (lf 1130533257969762312) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 140750441922748) (lf 140750642741316) (lf 140750441922748) (lf 140750441922748)) (lf 15906709733)) (node (node (lf 11476787339) (lf 7822230218754297856024) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 1130512369932877872) (lf 3154485291) (lf 3154485291)) (lf 59928820162635) (lf 7986896979)) (node (node (lf 26939175854093) (lf 94568603549726) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622097) (lf 7969732104954111623176) (lf 35737416622097) (lf 35737416622097)) (lf 9003002018649834406084) (lf 3318163)) (node (node (lf 17044108140563) (lf 7084369478396991160372) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543157) (lf 91269397528596) (lf 4362543157) (lf 4362543157)) (lf 1826971) (lf 3227973))) (node (node (node (lf 4630683653) (lf 6715326490739862650896) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459918) (lf 1130522263255973902) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 135255768875116) (lf 125908377247941) (lf 125908377247941)) (lf 7986798663)) (node (node (lf 95117487743115) (lf 116558433779736) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 1130517868833275972) (lf 130303739125925) (lf 130303739125925)) (lf 16040730823) (lf 16443547861)) (node (node (lf 97316511015049) (lf 7822338308443889827870) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557187603) (lf 1098953083654176776) (lf 3557187603) (lf 3557187603)) (lf 119311441748167) (lf 3457297)) (node (node (lf 118207768879239) (lf 1474612) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 135249997512726) (lf 1564843) (lf 1564843)) (lf 794719) (lf 3539285))) (node (node (node (lf 1543626759) (lf 98965710602256) (lf 1543626759) (lf 1543626759)) (node (lf 3691372583) (lf 1130534358420930582) (lf 3691372583) (lf 3691372583)) (node (lf 14564253893) (lf 882795691481956388) (lf 14564253893) (lf 14564253893)) (lf 1925227)) (node (node (lf 7526974222789667537028) (lf 94568469331996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1130537660848177232) (lf 1433647) (lf 1433647)) (lf 184723389906960) (lf 17249001717)) (node (node (lf 7748434236364146507923) (lf 7896026213243641315372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 114358605185036) (lf 99517816152213) (lf 99517816152213)) (lf 53332287348761) (lf 3440927)) (node (node (lf 31337759301653) (lf 7896125303430559924288) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 134151425392676) (lf 12953559197) (lf 12953559197)) (lf 1585320401457315920) (lf 3539297))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (node (lf 7046832167) (lf 16846274670) (lf 7046832167) (lf 7046832167)) (node (lf 15638077577) (lf 1044931877552980016) (lf 15638077577) (lf 15638077577)) (lf 1639370194458083372)) (node (node (lf 87420906365063) (lf 7896071240443822080028) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221903) (lf 91268592222216) (lf 131403519221903) (lf 131403519221903)) (lf 16309215443) (lf 8658018415)) (node (node (lf 86321931657349) (lf 7822239238048180518958) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 96766553096206) (lf 135801968418983) (lf 135801968418983)) (lf 14564368537) (lf 3359031)) (node (node (lf 119307280507017) (lf 117661971955796) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575599) (lf 127555160834096) (lf 12953575599) (lf 12953575599)) (lf 1892581) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 7895891089861657165840) (lf 1106053) (lf 1106053)) (node (lf 990878240020267148) (lf 1153059502443986952) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 118761215164496) (lf 1613893) (lf 1613893)) (lf 16443613413)) (node (node (lf 15944059559947) (lf 7084369463003828371480) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452171) (lf 1130534360165761072) (lf 11745452171) (lf 11745452171)) (lf 44535388872717) (lf 16577880275)) (node (node (lf 44533509398543) (lf 95668115193886) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477585) (lf 6494001586253917896712) (lf 4362477585) (lf 4362477585)) (lf 9003002017000365523092) (lf 3547567)) (node (node (lf 30238650327059) (lf 7822284277342989189172) (lf 30238650327059) (lf 30238650327059)) (node (lf 516157) (lf 118757188632596) (lf 516157) (lf 516157)) (lf 2056395) (lf 3227975))) (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (node (lf 6778429477) (lf 1130500273425743892) (lf 6778429477) (lf 6778429477)) (node (lf 179227241136199) (lf 135256305746036) (lf 179227241136199) (lf 179227241136199)) (lf 15638257863)) (node (node (lf 112711552835723) (lf 6346391615862070296604) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577765) (lf 1130534361507938372) (lf 130304007577765) (lf 130304007577765)) (lf 13624729743) (lf 1103514964915290292)) (node (node (lf 936828446616682632) (lf 116558836432926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 7969930263337716285448) (lf 12148170899) (lf 12148170899)) (lf 135804250415255) (lf 3277079)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 7969930271034297679894) (lf 2056363) (lf 2056363)) (lf 778271) (lf 3211609))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 11141341222) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077639) (lf 8707836070477622345764) (lf 15638077639) (lf 15638077639)) (lf 15906726091)) (node (node (lf 7527046286980976582788) (lf 95667980976156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049810447) (lf 1130537661385048152) (lf 61026049810447) (lf 61026049810447)) (lf 14027432081) (lf 17249001689)) (node (node (lf 29139004497941) (lf 105564659515436) (lf 29139004497941) (lf 29139004497941)) (node (lf 846776247694688404) (lf 135249326424076) (lf 846776247694688404) (lf 846776247694688404)) (lf 1549291054346960920) (lf 3195173)) (node (node (lf 48932092846103) (lf 8265096213702441074752) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 11140530214) (lf 1564735) (lf 1564735)) (lf 141302345441489) (lf 3178857))) (node (node (node (lf 9731907719) (lf 86871619387416) (lf 9731907719) (lf 9731907719)) (node (lf 3825606693) (lf 17181139072) (lf 3825606693) (lf 3825606693)) (lf 1044953874094915720) (lf 130307833233580)) (node (node (lf 10671497359) (lf 112160655638556) (lf 10671497359) (lf 10671497359)) (node (lf 7010555477762724118670) (lf 108860778528776) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1744981) (lf 2105473)) (node (node (lf 117108257235077) (lf 7527136368864564609070) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 118756785979406) (lf 135801968320663) (lf 135801968320663)) (lf 15101272217) (lf 3391803)) (node (node (lf 972861642219094152) (lf 1130480481410842632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819226783) (lf 13153894456) (lf 12819226783) (lf 12819226783)) (lf 1990887) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 6641530507245635469328) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 1130512367516958732) (lf 1302559) (lf 1302559)) (node (lf 1459212463857246212) (lf 140751448047696) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 16443547813)) (node (node (lf 42333143965709) (lf 7822284261949826400280) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416781) (lf 138002668585016) (lf 59926672416781) (lf 59926672416781)) (lf 130306960629957) (lf 2007157)) (node (node (lf 44533509398537) (lf 98966650126366) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766673) (lf 8560036922513145774088) (lf 106114751766673) (lf 106114751766673)) (lf 65426915254343) (lf 3260681)) (node (node (lf 84023517546404981246148614) (lf 7822338320538517733428) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 140747421515796) (lf 417835) (lf 417835)) (lf 15101305037) (lf 3244363))) (node (node (node (lf 13221601413) (lf 94567664025616) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1130531059751780372) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229559387742214) (lf 747687701855387684) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16040911015)) (node (node (lf 95118293082253) (lf 86871887822876) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 1130522267014070342) (lf 130303739076749) (lf 130303739076749)) (lf 999913480043151502) (lf 7986667575)) (node (node (lf 936845489248239752) (lf 8264925065921484406828) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308920467) (lf 78074720927756) (lf 16308920467) (lf 16308920467)) (lf 8191327264458147414166) (lf 3375389)) (node (node (lf 118209782145159) (lf 112162400469046) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 11006312484) (lf 4362575925) (lf 4362575925)) (lf 1827031) (lf 3490139))) (node (node (node (lf 11208302727) (lf 112159850332176) (lf 11208302727) (lf 11208302727)) (node (lf 126456052375686) (lf 13154607172) (lf 126456052375686) (lf 126456052375686)) (node (lf 14564335813) (lf 936839987327336486) (lf 14564335813) (lf 14564335813)) (lf 1941613)) (node (node (lf 25840603766799) (lf 7896017197248293535772) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 1130538761970434152) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14027432081) (lf 1153056760913527000)) (node (node (lf 46731190509573) (lf 7896161321232462676012) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098981675319459988) (lf 7969741114352389636108) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15101272279) (lf 3506473)) (node (node (lf 48932092846089) (lf 117660629778496) (lf 48932092846089) (lf 48932092846089)) (node (lf 532543) (lf 127554489745446) (lf 532543) (lf 532543)) (lf 1153045214564909264) (lf 3309929))) (node (node (node (lf 10268778629) (lf 94568200896536) (lf 10268778629) (lf 10268778629)) (node (lf 7046897701) (lf 1130511269750145062) (lf 7046897701) (lf 7046897701)) (lf 1486246156249423882) (lf 1957999)) (node (node (lf 11745222795) (lf 116558702215196) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 129751499767816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 64327135043605) (lf 3162371)) (node (node (lf 117110136348821) (lf 105564793733166) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107986125593821334) (lf 7231871352502177021966) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1827037) (lf 3408193)) (node (node (lf 253979) (lf 1130494775062216712) (lf 253979) (lf 253979)) (node (lf 96718788228421268288241712) (lf 15838576696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7315726437) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (node (lf 105014031999119) (lf 1130531059214909452) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369609413) (lf 140751984918616) (lf 15369609413) (lf 15369609413)) (lf 7047274567)) (node (node (lf 42334217805837) (lf 105563317338136) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 138005084799032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8707800064226900869260) (lf 1675403389523623988)) (node (node (lf 10035389090457605734408) (lf 7822284265248361283614) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995960976) (lf 8560081958509419560968) (lf 105564995960976) (lf 105564995960976)) (lf 65426780905495) (lf 3162383)) (node (node (lf 87421443301511) (lf 116560312827956) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 91269531746326) (lf 1548459) (lf 1548459)) (lf 14832738461) (lf 3244369))) (node (node (node (lf 1105927) (lf 7822203192758487072784) (lf 1105927) (lf 1105927)) (node (lf 125355869642884) (lf 137998776074262) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430036103) (lf 9002758795676143108132) (lf 14430036103) (lf 14430036103)) (lf 1908841)) (node (node (lf 112710479093893) (lf 6715389547731715719196) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 1130522267685158992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1071978770662473870) (lf 16577781975)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 96766418878476) (lf 29140480991253) (lf 29140480991253)) (lf 9076798001593970114710) (lf 3490077)) (node (node (lf 7896026202252887867526) (lf 117659958689846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 118758262374436) (lf 4094074909) (lf 4094074909)) (lf 53332690018385) (lf 3440993))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (node (lf 2617548809) (lf 16846094424) (lf 2617548809) (lf 2617548809)) (node (lf 14564237449) (lf 1153012772662345766) (lf 14564237449) (lf 14564237449)) (lf 1639370194860933164)) (node (node (lf 9961448981879765196806) (lf 7822239228152575868956) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 105015240155303) (lf 7969624018563054534664) (lf 105015240155303) (lf 105015240155303)) (lf 12470512451469814947858) (lf 140753999036632)) (node (node (lf 117108257235091) (lf 117659287601196) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258007) (lf 972854491232010252) (lf 65424633258007) (lf 65424633258007)) (lf 14564384921) (lf 3359023)) (node (node (lf 10330573028832560988168) (lf 116561923440716) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228243487) (lf 11811618864) (lf 4228243487) (lf 4228243487)) (lf 942181) (lf 3162479))) (node (node (node (lf 1006739467) (lf 95667712540696) (lf 1006739467) (lf 1006739467)) (node (lf 7046832137) (lf 1130533259983028262) (lf 7046832137) (lf 7046832137)) (lf 1925323) (lf 16040943791)) (node (node (lf 11745353871) (lf 6641602572536254922782) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622125) (lf 6125057697579801018376) (lf 35737416622125) (lf 35737416622125)) (lf 119311307530437) (lf 3227907)) (node (node (lf 7822230218758660702340) (lf 116559910174766) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 972855590743638030) (lf 31339772813337) (lf 31339772813337)) (lf 1810587) (lf 3522881)) (node (node (lf 1269899) (lf 1130512367248523272) (lf 1269899) (lf 1269899)) (node (lf 11806492703664571351088) (lf 127556503011396) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 7852630117) (lf 3408255))))) (node (node (node (node (node (lf 90119) (lf 5756068777307456864272) (lf 90119) (lf 90119)) (node (lf 1279055281468424204) (lf 1130534357481406472) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1153027620231151792) (lf 129755660517446) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443580645)) (node (node (lf 13624270987) (lf 7896017195049270280216) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 1130517867491098672) (lf 11745468587) (lf 11745468587)) (lf 42336231399437) (lf 7986896947)) (node (node (lf 44531361898509) (lf 94568603549726) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477613) (lf 8560027915313891016712) (lf 4362477613) (lf 4362477613)) (lf 8117540287063797563540) (lf 3449251)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 96766955749396) (lf 35737953542169) (lf 35737953542169)) (lf 1728715) (lf 3293509))) (node (node (node (lf 4630814725) (lf 7084261372214724771856) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 1130531059349127182) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 140753327095916) (lf 117111747289221) (lf 117111747289221)) (lf 6912794663)) (node (node (lf 112709673787531) (lf 117657945423896) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 1130522266879852612) (lf 130303739125901) (lf 130303739125901)) (lf 14027382927) (lf 16443547829)) (node (node (lf 97316510998665) (lf 112160789856286) (lf 97316510998665) (lf 97316510998665)) (node (lf 7717953587) (lf 1152996279987929096) (lf 7717953587) (lf 7717953587)) (lf 119311441748119) (lf 3490065)) (node (node (lf 118209782161559) (lf 7527136373262611120182) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 140747555733526) (lf 2056383) (lf 2056383)) (lf 6510338079) (lf 3359063))) (node (node (node (lf 2617368583) (lf 7084369458605781860368) (lf 2617368583) (lf 2617368583)) (node (lf 3154436103) (lf 11006148635) (lf 3154436103) (lf 3154436103)) (node (lf 15637995717) (lf 972867685371543588) (lf 15637995717) (lf 15637995717)) (lf 7449976939)) (node (node (lf 7527046280383705464964) (lf 6715398554930970476572) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 1130531064315183192) (lf 26941189316623) (lf 26941189316623)) (lf 184724396580880) (lf 16577896681)) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 118756651761676) (lf 103915996881045) (lf 103915996881045)) (lf 53332287332377) (lf 3473695)) (node (node (lf 48929945346069) (lf 112163071557696) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 135250937036836) (lf 12685058221) (lf 12685058221)) (lf 1585337444088922200) (lf 3162467))) (node (node (node (lf 1677860873) (lf 85772107743256) (lf 1677860873) (lf 1677860873)) (node (lf 3825524745) (lf 16846323828) (lf 3825524745) (lf 3825524745)) (node (lf 15638143113) (lf 9445705840024416354352) (lf 15638143113) (lf 15638143113)) (lf 130307900154029)) (node (node (lf 96216999387271) (lf 105563585773596) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 96766150443016) (lf 96218744414351) (lf 96218744414351)) (lf 14430134419) (lf 1720445434319323198)) (node (node (lf 99516339658901) (lf 7896026214343152943150) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418967) (lf 107761669537806) (lf 135801968418967) (lf 135801968418967)) (lf 14564368537) (lf 3408183)) (node (node (lf 84122707067016) (lf 1736788) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575583) (lf 129754184122416) (lf 12953575583) (lf 12953575583)) (lf 1925349) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 83572547584016) (lf 1138821) (lf 1138821)) (node (lf 990895282651873428) (lf 1130484879725854732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042086981) (lf 127557308317776) (lf 55531042086981) (lf 55531042086981)) (lf 15906676933)) (node (node (lf 24740957888523) (lf 7896026202248525037592) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772016811) (lf 1153059505128341552) (lf 15772016811) (lf 15772016811)) (lf 59928820162573) (lf 16577880243)) (node (node (lf 26939175837705) (lf 95668115193886) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751783085) (lf 747672308692598792) (lf 106114751783085) (lf 106114751783085)) (lf 9003002018649834291348) (lf 3490055)) (node (node (lf 47830836371475) (lf 7896071253637961613364) (lf 47830836371475) (lf 47830836371475)) (node (lf 499763) (lf 129752305074196) (lf 499763) (lf 499763)) (lf 1663131) (lf 3260743))) (node (node (node (lf 13221568645) (lf 6420241635954756255760) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 137998641856532) (lf 29140078338053) (lf 29140078338053)) (node (lf 179226167271430) (lf 140753863966836) (lf 179226167271430) (lf 179226167271430)) (lf 15638257831)) (node (node (lf 86321394720901) (lf 6715326497336932417564) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511117) (lf 1130537660042870852) (lf 103915728511117) (lf 103915728511117)) (lf 14966907023) (lf 2023543)) (node (node (lf 7674638247921714299016) (lf 117658348077086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308936883) (lf 8707836055084459556872) (lf 16308936883) (lf 16308936883)) (lf 135804116164759) (lf 3375385)) (node (node (lf 100615985488007) (lf 105565330604086) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 8707836062781040951318) (lf 2056347) (lf 2056347)) (lf 15101321431) (lf 3277145))) (node (node (node (lf 79187223900077411688054791) (lf 7822284257551779889168) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 100067236438150) (lf 16845684774) (lf 100067236438150) (lf 100067236438150)) (node (lf 14027382921) (lf 792724797640802342) (lf 14027382921) (lf 14027382921)) (lf 15906726059)) (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 1130538760896692312) (lf 61026049777679) (lf 61026049777679)) (lf 1843409) (lf 17248985321)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574692) (lf 140746884644876) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 123709622509781) (lf 3326247)) (node (node (lf 31337759285257) (lf 116561118134336) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 107763280150566) (lf 4362592311) (lf 4362592311)) (lf 1013431976714764496) (lf 3211625))) (node (node (node (lf 10268778631) (lf 7822194189957278826520) (lf 10268778631) (lf 10268778631)) (node (lf 3288637449) (lf 17181925504) (lf 3288637449) (lf 3288637449)) (lf 1044953874766020744) (lf 130307833036972)) (node (node (lf 11745239183) (lf 112160655638556) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 114358336749576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64327403610181) (lf 8657838145)) (node (node (lf 117110136316053) (lf 7822284274044454305838) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 129751902421006) (lf 855784546461073558) (lf 855784546461073558)) (lf 1777817) (lf 3506491)) (node (node (lf 118757524684936) (lf 1130481580922486792) (lf 118757524684936) (lf 118757524684936)) (node (lf 864796144030826654) (lf 13959299128) (lf 864796144030826654) (lf 864796144030826654)) (lf 1990891) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 6715317483540607893520) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 1130517865075179532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1459221259950268420) (lf 127557845188696) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 15369543845)) (node (node (lf 42334217707533) (lf 7896071238244798824472) (lf 42334217707533) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 138003205521464) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 130305886822541) (lf 1675403390463279156)) (node (node (lf 10035244958226898321416) (lf 98966650126366) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105564995961004) (lf 9002758780282980319240) (lf 105564995961004) (lf 105564995961004)) (lf 48934106488855) (lf 3326217)) (node (node (lf 87421443301523) (lf 112162266251316) (lf 87421443301523) (lf 87421443301523)) (node (lf 11584834534455200006170) (lf 9002749779680795328532) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15101304989) (lf 3293515))) (node (node (node (lf 11074183301) (lf 94567664025616) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 1130533258775068692) (lf 125906229436549) (lf 125906229436549)) (node (lf 1761479) (lf 7231871364596804927524) (lf 1761479) (lf 1761479)) (lf 16577781959)) (node (node (lf 112710479126669) (lf 86871887822876) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304812884109) (lf 1130531063107223622) (lf 130304812884109) (lf 130304812884109)) (lf 1071971074081079438) (lf 13798700558169410289718)) (node (node (lf 1204243) (lf 95669054717996) (lf 1204243) (lf 1204243)) (node (lf 1089971177462849682) (lf 81373255860236) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 9076798002144061571222) (lf 3391773)) (node (node (lf 6715326495144419672198) (lf 7896161326730020814902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575917) (lf 107763145932836) (lf 4362575917) (lf 4362575917)) (lf 14967038111) (lf 3318163))) (node (node (node (lf 10134610055) (lf 116557896908816) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652230) (lf 16845930564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638077637) (lf 972868784883171366) (lf 15638077637) (lf 15638077637)) (lf 59930564993069)) (node (node (lf 25840603750411) (lf 98966515908636) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943850287122137102) (lf 1153059508886437992) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 123709085556881) (lf 140753999134952)) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 9002758782482003574796) (lf 1499191) (lf 1499191)) (lf 15101272279) (lf 3375405)) (node (node (lf 10330428896601853558792) (lf 117660629778496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309039) (lf 129753513033766) (lf 4228309039) (lf 4228309039)) (lf 1153045214430691536) (lf 3178861))) (node (node (node (lf 10268844169) (lf 6715398552731947221016) (lf 10268844169) (lf 10268844169)) (node (lf 7046733833) (lf 1130517866820010022) (lf 7046733833) (lf 7046733833)) (lf 1679563) (lf 7449960495)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 134149546344456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12544308436063486623812) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 112161863598126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220062870) (lf 7969741115451901263886) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1810643) (lf 3440961)) (node (node (lf 1286299) (lf 1130500272620437512) (lf 1286299) (lf 1286299)) (node (lf 11806492703664705601592) (lf 16509747256) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852597349) (lf 3416479)))) (node (node (node (node (lf 1409392645) (lf 6346391609265000529936) (lf 1409392645) (lf 1409392645)) (node (lf 855771350710796430) (lf 1130533258238197772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13758931077) (lf 129757942218856) (lf 13758931077) (lf 13758931077)) (lf 7047274535)) (node (node (lf 81000833945388945089052676) (lf 112160387203096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307602444) (lf 138005219033144) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8707854109071898132620) (lf 16443662549)) (node (node (lf 79724190736521) (lf 7896071241543333707806) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995944592) (lf 882780298319167496) (lf 105564995944592) (lf 105564995944592)) (lf 103366625961301253300994070) (lf 3244303)) (node (node (lf 100615985504407) (lf 116560312827956) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 10066788374) (lf 1548443) (lf 1548443)) (lf 1008927826794610844) (lf 3293523))) (node (node (node (lf 1006706695) (lf 95667175669776) (lf 1006706695) (lf 1006706695)) (node (lf 125356406513796) (lf 1130511268676403222) (lf 125356406513796) (lf 125356406513796)) (node (lf 15503909063) (lf 9445480653445977653284) (lf 15503909063) (lf 15503909063)) (lf 197919140266084)) (node (node (lf 112711552835717) (lf 7084324429206577840156) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 1130531063778312272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1712209) (lf 16577781943)) (node (node (lf 14161191059) (lf 98967589650476) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 9395699724) (lf 64325255864341) (lf 64325255864341)) (lf 1777753) (lf 3522845)) (node (node (lf 7896026205551489900678) (lf 117659958689846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 127554355527716) (lf 4094009373) (lf 4094009373)) (lf 70925010329689) (lf 3473761))) (node (node (node (lf 13355901063) (lf 1179664) (lf 13355901063) (lf 13355901063)) (node (lf 7046750245) (lf 15570526312) (lf 7046750245) (lf 7046750245)) (node (lf 15637979273) (lf 7969930279830390702118) (lf 15637979273) (lf 15637979273)) (lf 13429720636300764741676)) (node (node (lf 87420906365067) (lf 7896026204447548293148) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 78074452492296) (lf 97318524477583) (lf 97318524477583)) (lf 14430150867) (lf 140753864818904)) (node (node (lf 99516339626131) (lf 1409068) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 1098955282677432332) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101272277) (lf 3457327)) (node (node (lf 10330573028832560971784) (lf 117661435084876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516143) (lf 107763951239216) (lf 516143) (lf 516143)) (lf 876647) (lf 3211631))) (node (node (node (lf 5033287691) (lf 95667712540696) (lf 5033287691) (lf 5033287691)) (node (lf 7046897673) (lf 1130534359494672422) (lf 7046897673) (lf 7046897673)) (lf 1663115) (lf 16040911023)) (node (node (lf 6420178585566483398790) (lf 7084324430306089467934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189365777) (lf 6493992579054663139336) (lf 26941189365777) (lf 26941189365777)) (lf 134704470319301) (lf 3260675)) (node (node (lf 7822230220957683957892) (lf 117659421818926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543159) (lf 1098956382189060110) (lf 4362543159) (lf 4362543159)) (lf 1827027) (lf 3547567)) (node (node (lf 1286173) (lf 1130517864806744072) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 129755526299716) (lf 141300197744817) (lf 141300197744817)) (lf 7315693637) (lf 3441023))))) (node (node (node (node (node (lf 155659) (lf 6641512492847125954576) (lf 155659) (lf 155659)) (node (lf 103914386137229) (lf 1130537656016338952) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922736) (lf 135253218738246) (lf 140750441922736) (lf 140750441922736)) (lf 15638241477)) (node (node (lf 7453250302387237781643) (lf 98966247473176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 1130522265537675312) (lf 11611234443) (lf 11611234443)) (lf 59928551710733) (lf 16577896691)) (node (node (lf 26939175854089) (lf 7084333437505344225310) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 9002749773083725561864) (lf 3288702993) (lf 3288702993)) (lf 9003002018649834406036) (lf 3482023)) (node (node (lf 47830836387863) (lf 100067638165556) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 9932570644) (lf 3825639449) (lf 3825639449)) (lf 2056403) (lf 3162439))) (node (node (node (lf 9463472261) (lf 7526983229984559317008) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1130533258372415502) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 135255903092846) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040927463)) (node (node (lf 95118293049483) (lf 117657945423896) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915728511141) (lf 1130531062973005892) (lf 103915728511141) (lf 103915728511141)) (lf 16040730767) (lf 16443416757)) (node (node (lf 114908697043081) (lf 112160789856286) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920813158069854226) (lf 7969876220142187741192) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 122610110881991) (lf 3522833)) (node (node (lf 100615985488019) (lf 7822284278442500816950) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 7969741119849947774998) (lf 1466539) (lf 1466539)) (lf 778327) (lf 3424599))) (node (node (node (lf 4764852231) (lf 7822239221555506102288) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912193109417990) (lf 11007123492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13356277897) (lf 1044925280483213348) (lf 13356277897) (lf 13356277897)) (lf 7449960523)) (node (node (lf 7527046286980976582794) (lf 7084333436405832597532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026184060967) (lf 1130533263338471512) (lf 61026184060967) (lf 61026184060967)) (lf 1712333) (lf 16577896665)) (node (node (lf 29139004465171) (lf 7822284272944942678060) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460757) (lf 127552744914956) (lf 134702859460757) (lf 134702859460757)) (lf 1549287205854937112) (lf 3490079)) (node (node (lf 31337759301641) (lf 112163071557696) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 140748495257636) (lf 12685058205) (lf 12685058205)) (lf 1585337444088922192) (lf 3195235))) (node (node (node (lf 9739988966106397196292) (lf 7084261376612771282968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046897703) (lf 16510050422) (lf 7046897703) (lf 7046897703)) (node (lf 1044953874766020804) (lf 972891874627551288) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 130307497500845)) (node (node (lf 9731956871) (lf 105563585773596) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 9127264264) (lf 131403384938639) (lf 131403384938639)) (lf 16309182611) (lf 1720445433782452286)) (node (node (lf 117108525703317) (lf 100067235512366) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 108861181181966) (lf 105015642742935) (lf 105015642742935)) (lf 1843417) (lf 3424567)) (node (node (lf 972861642219094152) (lf 1753174) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292335) (lf 135251742343216) (lf 12819292335) (lf 12819292335)) (lf 1990885) (lf 3195253)))) (node (node (node (node (lf 1204357) (lf 5829873768000938803216) (lf 1204357) (lf 1204357)) (node (lf 990895282651873420) (lf 1130494775330652172) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412128261) (lf 129756331606096) (lf 46734412128261) (lf 46734412128261)) (lf 15906676901)) (node (node (lf 42333143932939) (lf 100065759117336) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 138001863180344) (lf 1417261) (lf 1417261)) (lf 59928551661581) (lf 16309182643)) (node (node (lf 44531361882121) (lf 7084360459103108497438) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524526737) (lf 7231871349203642138632) (lf 97318524526737) (lf 97318524526737)) (lf 1761367) (lf 3178761)) (node (node (lf 47832447049751) (lf 8265006135112823734324) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 134150351650836) (lf 499755) (lf 499755)) (lf 9224371956932425629850) (lf 3293511))) (node (node (node (lf 10000375941) (lf 6641602564839673528336) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599370608644) (lf 1130512368053829652) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 179227241013254) (lf 140753998184566) (lf 179227241013254) (lf 179227241013254)) (lf 16577847527)) (node (node (lf 95117487743109) (lf 7084261378811794538524) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 1130538759554515012) (lf 130304007577741) (lf 130304007577741)) (lf 16040648847) (lf 7986896983)) (node (node (lf 936845489248256140) (lf 1294366) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282388627) (lf 9002983960264349253640) (lf 12282388627) (lf 12282388627)) (lf 135804116066455) (lf 3408153)) (node (node (lf 118208171532423) (lf 7822338321638029361206) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 91270471270436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1843423) (lf 3359067))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (node (lf 126456052433063) (lf 16845766704) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564253833) (lf 8560081975002093977638) (lf 14564253833) (lf 14564253833)) (lf 16040943819)) (node (node (lf 17043571204107) (lf 6715425576528734748700) (lf 17043571204107) (lf 17043571204107)) (node (lf 91276186993368266130636814) (lf 1130533264412213352) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1712273) (lf 17248985305)) (node (node (lf 46732801155093) (lf 112161729380396) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574676) (lf 7969732107153134878732) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 14564384981) (lf 3375401)) (node (node (lf 48929945329673) (lf 116561118134336) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 114360350015526) (lf 4362592303) (lf 4362592303)) (lf 1153045214564942040) (lf 3228009))) (node (node (node (lf 84122371432581) (lf 7895981166252251250712) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046832165) (lf 1130500274633703462) (lf 7046832165) (lf 7046832165)) (lf 1044953874766004360) (lf 1067481769849749676)) (node (node (lf 96217938911371) (lf 7896161312436369653788) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 118756383326216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 48933972254741) (lf 17248821441)) (node (node (lf 99516339626117) (lf 7896071250339426730030) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 135249460641806) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 680011) (lf 3350935)) (node (node (lf 118757524668552) (lf 1130485978969063432) (lf 118757524668552) (lf 118757524668552)) (node (lf 1581121) (lf 14496235576) (lf 1581121) (lf 1581121)) (lf 133056612319460) (lf 3449251)))) (node (node (node (node (lf 80273610948740) (lf 7084252365015470014480) (lf 80273610948740) (lf 80273610948740)) (node (lf 10551960982613777399830) (lf 972862741059141644) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1459221260487139332) (lf 129756868477016) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 9003074085041038983332)) (node (node (lf 24740957888517) (lf 8265006119719660945432) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 138004279394360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8707854109071898132676) (lf 1675403390463148084)) (node (node (lf 10035389090457605750796) (lf 100066161770526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318457409680) (lf 9445480638052814864392) (lf 97318457409680) (lf 97318457409680)) (lf 65426915254295) (lf 3195149)) (node (node (lf 100615582834835) (lf 112162266251316) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 9076536755975767752724) (lf 1564861) (lf 1564861)) (lf 14832804045) (lf 3178833))) (node (node (node (lf 13221666949) (lf 6715398548333900709904) (lf 13221666949) (lf 13221666949)) (node (lf 98967590576260) (lf 1130534358286712852) (lf 98967590576260) (lf 98967590576260)) (node (lf 1892551) (lf 7969741127546529169444) (lf 1892551) (lf 1892551)) (lf 16577781927)) (node (node (lf 112711552868493) (lf 6420241642551826022428) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 1130533262130511942) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1071978771065159822) (lf 16577880279)) (node (node (lf 1543675923) (lf 95669054717996) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 7969669056758351577100) (lf 1482805) (lf 1482805)) (lf 9076770979996205891734) (lf 3440925)) (node (node (lf 7895918115861830975622) (lf 116560447045686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 108862657576996) (lf 4362575901) (lf 4362575901)) (lf 1826975) (lf 3375457))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 3288653861) (lf 16845946950) (lf 3288653861) (lf 3288653861)) (node (lf 14027366537) (lf 1044926379994841126) (lf 14027366537) (lf 14027366537)) (lf 59930162339885)) (node (node (lf 25840603750407) (lf 98966515908636) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524510375) (lf 1130537662727225452) (lf 97318524510375) (lf 97318524510375)) (lf 15101206673) (lf 140753999134936)) (node (node (lf 86321931657363) (lf 116559775957036) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 9445480640251838119948) (lf 31339772698647) (lf 31339772698647)) (lf 1777879) (lf 3391789)) (node (node (lf 10330573011789929414664) (lf 1572928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228309023) (lf 135251071254566) (lf 4228309023) (lf 4228309023)) (lf 843877) (lf 3195245))) (node (node (node (lf 684626317392527492) (lf 7822203197156533583896) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825606665) (lf 1130522264866586662) (lf 3825606665) (lf 3825606665)) (lf 15772262603) (lf 7449927727)) (node (node (lf 10671480967) (lf 117658213859356) (lf 10671480967) (lf 10671480967)) (node (lf 1450033) (lf 135249057988616) (lf 1450033) (lf 1450033)) (lf 12544182333624451366932) (lf 3195139)) (node (node (lf 7822122132367603810436) (lf 7896161322331974303790) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 9002758783581515202574) (lf 35737953558581) (lf 35737953558581)) (lf 1810635) (lf 3473729)) (node (node (lf 1302683) (lf 137997836550152) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601584) (lf 17180917816) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7047258181) (lf 3359103)))) (node (node (node (node (lf 2483134469) (lf 6420178585559972954128) (lf 2483134469) (lf 2483134469)) (node (lf 999886538786652302) (lf 1130485979371716622) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14295801989) (lf 135255500439656) (lf 14295801989) (lf 14295801989)) (lf 7986864231)) (node (node (lf 81000834017446539126980612) (lf 112160387203096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 140754333728824) (lf 97318390292645) (lf 97318390292645)) (lf 8707854107422429315212) (lf 16443662517)) (node (node (lf 97316511015053) (lf 105563719991326) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 972852292208754696) (lf 1466419) (lf 1466419)) (lf 103367511432038939215151126) (lf 3375377)) (node (node (lf 118208171548823) (lf 117659824472116) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 108861718052886) (lf 2056381) (lf 2056381)) (lf 1826911) (lf 3391829))) (node (node (node (lf 1543577607) (lf 95667175669776) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682631049348) (lf 1130531059885998102) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14430036103) (lf 7305703376888051138596) (lf 14430036103) (lf 14430036103)) (lf 1908967)) (node (node (lf 112711552966797) (lf 7895981168451274506268) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 1130533262801600592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53331750395921) (lf 16577650871)) (node (node (lf 12013723795) (lf 7084369473998944649260) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 107761535320076) (lf 64324987297813) (lf 64324987297813)) (lf 53332287348821) (lf 3359007)) (node (node (lf 7896026205551422750854) (lf 1490998) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 129753378816036) (lf 12953559221) (lf 12953559221)) (lf 70925010280529) (lf 3490145))) (node (node (node (lf 13356032135) (lf 6641530511643681980440) (lf 13356032135) (lf 13356032135)) (node (lf 3825606695) (lf 16846225512) (lf 3825606695) (lf 3825606695)) (node (lf 15638143185) (lf 9445669805729839185958) (lf 15638143185) (lf 15638143185)) (lf 1639370194860736556)) (node (node (lf 96216999387275) (lf 100066027552796) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 81372987424776) (lf 131403519221927) (lf 131403519221927)) (lf 16309199059) (lf 2056435)) (node (node (lf 117108525670547) (lf 98967723868206) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 81373390077966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622493337) (lf 3277107)) (node (node (lf 84122774184073) (lf 1671244) (lf 84122774184073) (lf 84122774184073)) (node (lf 516127) (lf 114361021104176) (lf 516127) (lf 516127)) (lf 942187) (lf 3244399))) (node (node (node (lf 9597722763) (lf 6715425574329711493144) (lf 9597722763) (lf 9597722763)) (node (lf 10920724719606016802824) (lf 138000520904752) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 1679437) (lf 131407344877742)) (node (node (lf 1187857) (lf 7527046288075924013086) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 738665109437841416) (lf 4362477615) (lf 4362477615)) (lf 134705007206597) (lf 3285391)) (node (node (lf 7822230220957885309060) (lf 117659421818926) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 82473304375316) (lf 35737953558553) (lf 35737953558553)) (lf 1827019) (lf 3178821)) (node (node (lf 10478020865789331144716) (lf 1130522262853320712) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304816) (lf 134153572876356) (lf 106115624304816) (lf 106115624304816)) (lf 7852564549) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p24074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x357a65dc05f197536561d383a306dd364e0ca80169b23049403b40dd81ba005a160c05305ba094215dc2bb07360b026c7c577096d36360a281e89b0b008c6c24c998ae61dbe2bb84b28edb0f9c64c473b8e760e543e0876c8e9b1dbc3a64d8b88ea12726c4c64918d533261b58cc89b0f161429d466d8b3619b227ac4f50f721e7e3fa879e9b0b17dc28d4d838e6a0fc26c0c05b06d6346a6bfc61b085d35f60798016886314542184d7b8102163a6bcc64b0b1d35de32486689aeb04dc0e28192895b12b42c74007800e0362672c5a319c91f5e35f8cb289731fcc3eb44b5896a15fc25c4d738bfe13cc34c471b8fe21c6a3efc7eb0fbd1da63fc8769072935c66b487c68e2b1c5403345d78bae10ba38ac7150ede1e44216450d8d7e0dca284c5090aea14326b7c6b90bdd35b635f85369ad710bc6b4c0d90e3a1e2a6b3c5990415356e2c2857f0a611e063c087f30096356a6b2c02309de04dc20b81930efe1ca63f887289ac70b0c33c4d6188ea12da6afc2dd19b9357631086788f8f18842174369808210ba1b1c36306d20eba3c2c7f30f8e1782381c7030f09356e3c48d069aa335440334d598e4a1d026abc28d075d355625781309aa7006c29c4d518e2a1dbc3c88d069a9f188c28984309a9b0b7c66e42ad855a0a841d74d4b996a1e22294c5ed0cfd149629485250b1d14e62ff84ed082d14de29b857d0a71352626e85348a3713bc20b43758c46146c218437386e60e841ba4d47804e047468e471d8fd61c726a2c00f001606d26a1c00b036d1cae3f0872a86a71344676435186a60e641a84d4183e6168c1ef86e518fe085a69fc5b3086a14c269ec5910b5a1732659c05f196534ee0cf85b50a6934e61d983b512792e2e0138077002203120dec1bd170e073c5f741bd839a074c5c541b9837a004c0dc4d379a6e34e45de827117e134e613a827d176534de5788ae704e62b8269ac031046d32461e885a50a3d222e1c383790706222a5cec47509652dfe5bf8b8b17de070c5d04b7f973a2e1c0e58b7e973b07440e28b9c8ddf04e40ba46718ace1bba2aec5910aba1732336c015015232422f2c6710bca19b23acc7e50eb134ce25c84b1010a03f2698c28305a508fe30a823e873b192433f4223873a0e5c2d882229a5f03c400b4d2d87ce0db2695c139036d34a62f185e50cfd1bbe37785d29a4f16042594d25827205ea691c173069d348603f80fc9a3f16cc2c74d1d80fe03120a0c1f70282163a68ac15f1a29346e31b82548bab15cc2ea4d198b5e17342eac5770961174e2ea85730ba5345e1af87ef8ffa1d9e3f787669a2b16641fc4cbd87d632f2107c1f5041d344e2d885cc9a2301fc0614d0f89be1a42686c7890fcf1fcc3f34d0b850e005a684c3e307fd341e312842e9a0b012c2184d0386520eba680c6330bdd33fe2d784b299fb18cc029825099f7013c0414cf997921e5a3c3c7870fe21c3a67bc28505d51e863f787a08d1717bc36f868b0b1d17e600f85f9045d33d63dc85c497c70edc1fa4bc98fe21e1a12bcbc917c62f4c12b8bbc97c709bc1318bae97932ec45f1825d179133ce2bd858d09311a2636f868899e317dc20a4cef88ea1262676c5af0b991a26344858e81070a1404180fc819704e40bb40c7818e00340654ceb897e045a646c3e91919147e28f85c499d3165c20c849899cf07cc1eb8185042d1be62e3851f87ee10263df87c10ef108860fb822082ff147c382874282f305e4007817e880f10241cb84068def002437c86f699cb171c671c6e719c31fdc3db4ca3861a328a66fc7bb0e631fbc39844ff8c72094227ec4fd09fe163a66ec62d04a1336e04182e501f933662cb849c99af1a9c36c4cd586520dba3d6c03702f51bfe37f87ad0a8d334e01c801699a3131c21344938c1a124c21347e98b2e163a3edc7f10fb51c0e38187e88e971fcc3a5408783f6021a667c7e10f591d2625284a305e11c2e3a485c70e161f0a666c2530c5a18e42354cc5802a06fa39fccc50e7d332e33982f0999318dc1294cc7827206d263bc59518ed33163fc87b6998705c40af80169983056c0b58016841b16641064cbf8b2e141265ec5b703ee03ec1114caf83ea32ba65dc63904a932e61e18404996f0f0420147198fd61c62656c1f519591f663f587d8996b1fcc3c04cb38c72094a658c7d90fd61e0a3d2c7f90f491ea639287b88eaf1fd43ab47a78f821ea2382c7050f4d32be2cd8cad8786083a655c3c1193d1eae3c087f30f5531e62cd8c7899531e043f987cc994f19243354ca5850a0bb2651c3c107fd328605d820e993f0a1415e47078e0e1c8c08b47358ee61c963fa87348e131c243924141828208823b0c7f50ec1327626c851e993702f411882be99330ca464bc285078a0eba64ac3c702ca0fe2649c31b05793246107820b078e05ea647c16d03dd32360fb819d04411f1640183f30ef71c2c3bd46f58dea1f142f04c8b8ffe1d763f2875c8eb71fe43ad4c898272005a643c1f70445321626e850699071dc4640c7f90e7d31fe40087478f821d1a3fbc7f90fed31f61df83fe98f71fdc3fc877098f307d405f8c778792083a63ac7090e7531ce0f88091040a045c1fdc7350fea1c82106c1f502ce08321fcc1f504190e2e1fd838b07f131c60f883b7040531be0f985a507a2085a636c37f079a0fe2635c47b0961) (q (ReplayFast.packedGroup 6 0x12b26e2c601082932863008ca09b8711dc3284db986520dc26dac05b17811e1e01e87c70f0e019a6d7c613047936a619483e706e136662b985349b23178c11d4d6f878a327a6aec1990285347e0158053178133c6304823a99df137468f4c738afa173261fc05100ed2f0e0ef8076978318b4304825304a208f43b6823a977f185411e4bb787820ffc1d182bc976b185411d4bb1855208ea37fc4310a2a1bfc3c64b99805608da446c05300ed0d5e1b981cb06ae22325c0c04f00ed2d860b28765878e166c1fc44a18eca0d7a24dc49b0aee128209ac0230269292631c80ed04a1291e67784750ae612c2173c2e70c660952522c13901ba34aa3f9c2e70f651f7e1f4837088630124218400380062d823dfc3e10801175e010848b0bad180e2e2870d0f71175e26187990f2e32d45e485d68b770ca41a545838c6e0942280c57d0b0a12da260c7cd0c7901162c1858d0965000e0228003008e2eec232845b177a2ed430d85f7085e0d8e5e487cb0c79036e3018d7680fb1404213404580fa000c21480451772014c3df8dae80fb011400184291772014c29e83630816119c316825304a2011c03e80db09822f1206dcbb30a7a36a40e081cb1b6a1fc45cc407d948a014c316825306aa094416185bf178e01f43648bc480fb16fc2dd80470c46353c289878b0f1a1c743ef879301b6036435a807d0bbe1a0c1ef870d0ff6357437344c1896a19ec3208d6e86c70d8c5da845d17790d8e29e8003177210a4022863b08ce186c023842f17921f2c6dd878d199e00b429e805306c603fc6d78c7300ee2efc24a82af018e0704306842702ce13ac0f485471992144c5e2436386c6186c023842f17921f2c6dd878b0fbe1dac02984c10c7a130c2ec85f108fe35745df82c304a21f462f486688983014c5e087b51761000e6c8800306c709e45d940038006011402983630f7e30fa1b1c44f1775000e022805317721fcc07f8daf18e6291c5248bb70f6a1e6c22884470c7232cc5e081c1177a2ed412883550c3217dc16182d70c7a1f343e587cf0fa232d43ed876b199e361433c8b810c8a077c5df8b99055e010c00184c10a9211fc28b80c7178a081c1b14003897e17dc3e687cb196a1ca46788411000614fc0c947f397621fcc6c8804500a61e6c5dc8bb7088e2ed459c85398ff2122c29c47f3808a014c3da87f3178612d26c8cbb7178711445de47f3808a014c3da87f300862edc2238bc1176a2e6430c85f703be2e045cbcd85172b32a431e47f39772011402987b500e601d40298bb7088e18e45e08bb504a218642fb82c30c7a1f343e587cf196a1c6c3b587f91b0a03642618b39170201e423f801702ae030a3d8c3e508091eae3538502808b2ebc0228bb104be2eca2a5c59119d914e66cc84c2808b01145b041fd8a961eac2094045975e36e40228dc2826b13bc209404588ca2eec5dc80451a0e371429c87890e2e32d42288465172a1ec4038812516721fcc03d80210916027437b841303fa04d42758176972b31cc3cd80511732364445281cb17651ec65dc8dc50a72114423287b1173236445d981cb101514e62328bbb1a0e1e346678789196a070429c81df173214542a3854909da16fc5e186cd178d14e629c854b0a9213b42778513172a1b145cb45398b7e2e045e380230a721b345e147f397021fcc59c4dc588ba2ed23d8c0510f61370e6dc8451176d37062fb863c9b53353c2898da89b7f1c946384dbd8bea18f26ddc5f30c7936e66dc8bae8f631ec403b4db9977a099c5d94db78b721bc26dacb81176607445dd4db382c2050a3fcc0210ff136c62ff84169b3f367c06c4daf82162ec26d6c3c307f136ae1f2821c9b531e3466785489b4f0fa410e4da58656050a6d1c63304a6005c6d0c32f0285367e38e86fa9b3b15fc2e64d9b85be33f26ccc76b0f05365e2d8821e9b232edc5dd85151731359623c808699f316dc10f4ca1891610522ebc5d708291ec600787b098e72d840828b38898b186c2178cf909891fe62458cf08feb1b7434386da868f0d1c28147f3803a13bc24584128fe304e43d847ed8afa16142594659897219623f5c0a1002d1f962d88c868fc316541e3820e8f93165410547c199da16bc6c747bf896a1ed616f87b38c6609423d8c1b703760fa42db8c868edf33b42d7876e8f5f07146b2479d877a31ca3cdc0271b21080e0f88202843307cc10c477d8b363282102c1f1040907fe0f881fe840307c4100421783e6085a10ac1f304291cf63be873c8e4f1df4393475f8f821d7a026c7c100991e563e087be89b71ed426d46fd8f6a1bf2380c7b50e011e3e3da878e8ea31f943a847238fca1c8a386c7f50e190e563fa83948ae31fe42b847638ff21d8a193c7e1064d1e4e3f087ec88e71fac239476b8fd61e6a38bc7f30e2d1bce3f886f28bc31f242f045718f5e15c23afc7b30ae11c363d8857089b71e7426d44738f2611ca37ec79508e50e563b58394864f1d7c193404d8e1a0132004c6fd00111bee37d80088de71bcc00447018e0200226b3c1f51acd1f1e02387c69a7b1654689454d8a9a34f2687c6df1a1d341e0258d0699470f8c6514cdb80ae336a63bc1f518ed050e0fc81428d231b7c348420983ea0822105c1f5041508460fa82108ca31b84328421f83ee087a112c1f7044908760fb821c9993016c6644d5f80ae) (ReplayFast.packedGroup 6 0x3c9e1218bca9e4b1d6439c4f2384623442790c05b04a13c7e2ce858e996332c432e4f1d82ba05bc00b4f1b8e6a0fda778c5971de13c6664183f69e2f320c10c4f159cd60882764c5571d9103be07780169e270e9c1cd828b069e0d3401a8f1182b2005a787c32d0d2135ce6b984f28ca311ec3284f0d8656005a785c59b04213bbe0b68eee8b1b057400b40c18af61634060849c9e1300c46784f07841e0fe40178d1c9e0b1cd41c54f03821e2cea780c3af051217ba77fc79919cd3bf63e58bc90f8d0fc664183f09df700cc2134ef9802a06ea77bc08902353bd6029824c9de70c645f44ef18832125a777c4191ddb158c2844eeb82e6084275bc5991d6d370e1448dc29dd31dec1fa4e4f8ac6393a773c5a904313b961e882189dc7131c6744ee1898e362a76fc31b17d13b761f483ae976300c45d84dfb878e37ea76dc18f0b52085a76cc16d0a113b5e5da823b005611ba30bc41b0c2d3b561c4838a849717bc35e824b06dd3b4e1d382be9da30d0c15f46bd8d721af42f747df86521f7a767c3c707f13b362d984b69d9702547334ec9886a14da675c3db19d5131608584c4810b07d40424d71808e35c2336c00d0cd9348e3538d229d430f947504e998b423a62763c6191b753a0e1818e829c0316ac7004dff877637fa524c05f1491328600f8ca08a37008c28d4e71877a39c2759c5ab1d6537d61ec8df49b8b00946e24ec58c5e0e72279c02309e537660288dd89bd70f246f54dfb8b3237ea761c60904790dd602483749d830f943f2477d83ea1df275fc3c3041903ee2db80fa80fb184403e4bb580722ed211fc039047d3aee1ef8c810fee3aea75ec3e51cbd3aee2d58eb3042e1ab40c085349d73360c7384eb787f2083c03f8cc29d6b05c41084d238652348a759c3df0dc937d62d38df49d6316ac64087f7042e0d6437240fb87d603ec1124eaf8dda3ab62d185c49d5702cc71b4ea98b421712753ca19142e163a6d3c1b11b4d05fe0bf82169bb708646ed81189d4b16a40c382169d4703ac0954ea18626101274fc5b71d3b03ac6434e9b8b8a338667086e49d3314fc64e4e07833a0fa41b642ed85da0bc403f8e069a37015c68d4e978b36083a74ac093040901f601b807c9d27165c23a8cee9d23014409c81df0375204e2638b9c900f01540df4805900a201c0a68812900b05540a788049d1710e42344e8980623a2271ac0391c69064e02b8e8a800f001c0c94e8f81da04aa746c02f025535ce3818d729d1707ec0fb82dd01f93a2630782b304753a1e09184b29d0b00ac71ac2ab1c6903062c681f50af607ec06380c10066125a654c56108d929762d58218949718f465487f893e327c452e826914951e6664183f489ff017c27f46f78ee60fc22ebc7590eed027e0d28e84800b122c01084c30bae1e640028717013d104e65a86f70292104a742c6bf06e13a0e17d88329ad7011c6b54e81808210ca73fc6491a0139f626781329cf701ec081809e9cf3123c20a4e778b4a0e3a73ac3d107e939ce0fc81fb002d39c604d82049cdf183430585029cdb1b84327858e810b1664042807f0b1e0e7c1074e6b835206bc00b4e698b4607c43864e67860e019408d4e6587d216d40d882209cc70fa40ce821c9cc316d40cf821e9cbf16d40cf82209cbb0fa40d6821c9cb739443d485c49cb339443d485c68e4f1c9c3e14e578176084272ac5850afe14d21c7c219053b1cfc2e24299853a0e3c14c4d878b66361c25d4e5389ba16cc21a854f1a8334fc29986ad03023502728c3bd012208122d6c5ad0aaa17322b7c4d90a8213e2240c56f090213da179c5b3087e12ea177c2f307460bba6b3c1671acd38de1e38e369c9f059c2824e4d834607b2725c0b50415173e2d685ce9c9318dc1274e4781120822722c4e50285390e1df84029c83015c1264e3f996612d271ec3df0b561b9a71dc47d010d38e61f1831107fd38de0b282089c6b183c11d4e2787c6389a294c5eb0a510d4e2ca8352999703346654e3387c6100a718c60f047138be12182ce9c5b0f0c6ee4e2b8786100a714c0b5195d389e1888c7c9c3b11f470e4d2d849234b2712c3d30dc9388e1f083fe9c3f02bc70f4e218dd6382a70fc0a3002d387607080869c370ca41a747ef86be1fbc3724e198ece1d0a70bc633049d38461e48e109c2b13840a14e1384b6313a3d1c73d0f4538462ca8dea9c1f02cc10482bd056e058c307823c9bef0f041868df69c1b13742994e0b89a2174a704c16d069d381e02b80168bdb179c2f64e058b5e173a701c05d198d37c61f58df09c030f7c3728c7f043137fe0a582029bfb0e9c15c4dfb82e60fe26fcc3111bef0f8c2024df58d661b926f9c3b9013605540ff4df181d21f926f7c0e905e137b6316824e8f4f1e9c4004deb8166083a6f4c2b7051219a22f6c5ed0cd1379e1f08c7c9bcb00d411b4de383021ab41b84de18c1208e26efc595041d37761f0840299d7025406982fd043233ac6edc7230e8937660ef8d2a9b631824015823a99130154644413b82760cd2173c05705cd13ce2798db08fe7015c3f94dd7806208ea6eac6130471374e1fe83ae9ba316d46434dcf801608f26e6c2510eda094a6e5c035068a08dc1e486ee869300d430983490479372630a8039084d371e19a85e70479149e65484148a47149c291858e895b00e45e044ab8956))) (q (ReplayFast.packedGroup 6 0x5400980fca0af12bc25384668d1b1844355413f827e1a3419a45a986420f5c2d450558aea34fa824c59b02c641223e2c7c51be9414e3538e08a0a3068c02781ec9e2b16d478a40bf879202fa75ac599079202e475a4f27878237726eac3791e4d0b561f382d4893f37547188d35047e379424f504f967a34d45d9504d8ee23e32825c5b31d75412605d820aa08f10fc03050459b2a0afa821c6b709c614c2618cd2f1862005a345c6350d15410614183b907291ec61e187b0a01716cc8054ca7994e1924817503f894e362a81ec60f0cd11a3e34784e5066940ee3758df6a0730cc41b74d8f8ae6363a774c3d31dd1139e2738690a06f32043fb8cca9e8f0edc7a35035886a11b2819c725203540c61c28e131bfd40be2f1867ea05b062468b502b865e0dc2814c62b0bdd409e1cc83709907320c76d50158d1a405268bc3d90d66345c6fa502580623b0a16bc2d71b29408e015823c85ab32043fb8de3074e332a168c2d507220b42810c6bf034a143427f8fa2a03f19ac2c28ce8a03b1a8c36e501b877605541015019879a0fd2665c3df1995405e01481749db70f5c76d4d3b89ba34ea314c6290d8138663928202977f00e45df45a9831e16a41af8e19042d40560078334a027003c0098076a0231a8c2f74fc59f8a2fc2807c031005e0d2a292c52517c13c966ac8e708d373c943b846978d36176c34b500d876a0a5a7b7d0031ede0312805c4350975402632584baa00f002c0bb5005869e00d41a650038022002c0624eb18b560f7c10b4a5d87be3ac2285c3df14b903d61f580f4893f165c24f85850a1540061e38ffa9fff15b423740f59f3203d4028821c9ffb3fc4015834a9ff705946eb8e36962f099c58b4ff9898e12da7fbc4351ec316cc7b042ef8ce603341774e3f9c7e0bba65fc7310e8519ae20c8cbe8c17182c335423582de08d41a84ee99dd21b9a7fac28b1c753fce70c835c9fe30d2c7ee823a9fdf183c3354fed98ea1b9a34fc3290d4a1a7c1254d578dc2355a7f5c67b0cfa17ba7f4c4dd0a9e165c20c85029fcf19cc71e4fe5835a069c00b4fe3811238ea1adc3d90b563acc1ad82169fc300bc01883509f7f3efc1784e578b360f1c72b4fdf89ca163a32fc5b70cbd3e361da83f68a47148c2d98f8c8cdb1d0c39881d88b1b37ec1e381f50b362d843be866d0b1a3b3a0d8c3e9036105ce353859902e5375e7ee8dd70695378e2d583df19021fdc6f14fdd8696184c1a746638b6e198a76ec3291db93e962d485411f4905ce0b98c849e4b1fdc759429b9e4a0a6a7edc05503693f661418294990b15446424fd78b6a08927eac3e5190d3f4e2cb84969fa316dc6464c7598ea20027d0cf2505292bee5868afb04e62c4a2c1cfa10b060dc27e7c5870af21412293c48f0a4d2bc65788ae7179609a45f84fcd83de07942ad81be9c271cd41fa417f89b216a40bf4c419a42002c6884c31833633e257ecafd1882384c58d4afd95fa09a413a8c309f971f643e74fc9876e3f1e0a682029f8b09745e54fc385520d2a7e0c04f00a60baa7dfc67d04a60baa696c1a11a592bf657e825d16153ef60a6856e9f77109c6e48033056d3dd61e282311ee93ee61f284029f6f18cc33f4fb5812608027d9c57f1f63029c0434faf84ee09ec1308c569f5b1a9c6684fab9a5e33e27d4c43709693e9e27186b70d3e3c3a7d2c4d902fd31fe1ef85ab18fe38f27d1c55b0a6d3e86194836c9f3f16dc7cec22100aa321a7cdc3c502de02e41044f9980ee3e5c01482089f2f009c03b4f959a5e08727c9cf8f13ee09e45004f918ae615dc25d4f8f93ea29fc13e8a889f1b11d425d4f8b80a206d27c4ca7f14de09944fa40838106348415e4ad5886a2a7e2d984b094172a7c56a827d14153e1e31b805704a13e163fd8df4987f351461f4baf8b520f7c6fa818f18fd2b8e571827104ca2eba571cae304b22b82578cf8504ce09945784f8597a609f45714f518a523d427c1c343075d3e062ad8f5e9ef706747bd8e069eff05140f54c3d98b62c5c1388c3c9e9b16dc1108f4d190d3df61398bae9ef70dc431b825100ae08727bcc3c5046205bc1a54f7784860e045864f75804e0ada7b9c6ad0dd13dc602d87b49edf003c0dd4f6d87ca0ffa7b5c05304a5391e723811a9ed31bc45fb4c9d8a8232720d8c6bf03620dc27b3c18104413bae2cc8eea9ebb385c7ae4f6580b6361a7b1c59b1b153d863f685329ebf392465d824d00b614da7aeccbb1c8212d27aac3291e161db436f8f549eb706ec7acc32b02720d2a7abc6ad1d65198e1d0832b0cbf34bc64345d98cc6176432f4f5586521db41f386e1049505b6353816d06a13d4e3b487331ca13d4631786c09e9f15b40f74ed3878a3b4c1a54f4d832a34ba146c28d0ca1196e25c865a9e97129c6094f49886a11a27a3cf1b1d293d160a282029e870edc74a4f41809e01540f34ee99dd2200a79fc43509693cf665985369e77068c79cc43b0a6d31fe63f82169bc73acc6f182169e6f15d42c2849e9e6b1c941848f338ee60fda665ce3d1996297207dc19f01f53cc65358a6d0ed93cbe3708289075d3c2e1e282330d4a0d326c9c19b1b2502fe05f8f0a9e5b08cc35283508e0f1c1c3a24d2f81ee34ba6bec3db043103e607c8d7c9e5715640f640ef81ea03ba794c23102d20d4272bc16f1cad3b9e06983db1dcd) (q (ReplayFast.packedGroup 6 0x1b7c0f085ee86eb3fbc53041e1a1d243b4309860f0be2188c1cf85790f0a2b3c5548ad70c7a1f343e58cb5179213cc1ba87c7146a2904513803503c204e402a801700fe2874010841709d6083c0654785a1da155c32286130be243b431186ad21d23a045688681152e28cc01a8a250f0a1e22512c6ad074a0ea41ba87c7147e289402a81e1027234ac0dd80ef04a20dba740c6450c4618f43e58bc90dea1a043578e8108c2281a876c6ad21d243b430986d8a1db1b8436f85eea1d709dc1308a709d4f123c75350e7898e439a874c6090dc21b7c31f85eea1cf1b8433444978b1615e424c8e89092d43967f783fea1c735cc30a863914f20984544449d8b1615e471a90c9093940a67f78a808e9b27cc13189f4848f1d341234d738c1240a2519cad1154e2b4c51986811ae518e637086df0c71438624489dea1bb144c215452b8a56437286fc0491afd437636f863706d61b02814c6e10dbe40a286dc0310552436608f8d1c94f7099c53d4fef8dc20aac7f750d78d7614c286ac1d10a8d434e2ab8530a1a31b8436f86150bdd2ab62fb85f51559433e3768e24a19b0f0c10446b58a26188c35a442f868604ea000c4890bfa10bc00084149ae70cf46b94e8d80523a32865c3d10b4a1be261ec5b107ca08823f4c4750fd12c2661e826504b22c22864c2a9176907260e485150a8d3c261548f089a0b18946824c498d922fda571cae317662f2c12d8ae6804b00941174c439892310c2768c44a18f0e0c1f94f1b9e3631c2847c53f1d512c8e8478e24963b2c742768b22a18b16142bb8502a1873ee420383c1062d430644e88710136218a670c5a319c142fe2cb8502a00f004c80350bd877e422c2014f1587ca3c5285dc18507ae0a72737c00d001601cc8354d799cde19a43708d78a173356410b50b79bfe3564752502d864240b285ac4cd19d938261948e08a167015c66e4dcf87ba2c6211cc24f049a178c6e74237846e08e400585e304a542c63bd838a9c9f166472744c5808e1312854c3b721513fd61e18fb89a470f1c6914ea187823a82273c0f31fe90cce19984e6851b19ec1464e0f8792383a522c055148925861ec8960a1470edc85150af81d604c2671c5a319c61712856c3bd040942ae0d28d6c98eb31d46384fed9fda0812854c3bd1299429e0b4823106954296008800b0191428e7098204917b056445e46118c22109a850c0d320f5427e1e88ea497c70f445f14d7d81a635f284ec5810b1612da84dc5b30a6512ee2be84baa1332bfc2e346398c7217ba61cc97b0a7e25fa619c9cf0a7e27525b1c92d0a7e24aa599c5a50e661c9464087b90432042c2e34add96c630cc56e810d1665125624a8c38a12f33242984efd9dfa3b1a84ac5a30df1424e2c285770a0d42461de8202a11f24c44004ce199c2171a846c5a31d5e0f4c671508b87420e5c1a6508982ca07ba00ac015001e03125a1c48f168505de09e81769e470f1415c8f2305793ebe2b6846c9f1f0f4c6724eb99d723e3a7c9c5810b1612c2684c3bf1a113bae1e38eea9bfb030c1188dfd201d36ce2708db28d430cb43504edd83ee3b7275ccf9304ee09ec54b4b0d9e3a0fe2585cb0d1615343e1db820491fb23f41858d0e9abb183c33748c79fc2347245ec4e51ab922de46388bd060622da463c30905fa231a44ac6050c120d32449c8951126150c4e448958a8a14fc44a4e9b9d36228c2a189e29d37151429f88a69643168c2e287b71902142c4154b1b877a0c1475c4b198b463a6a589cb1b16312c367d78b1304c609e45864b139f5e2c4c12f8b20a10f0f1c7868f1d069d42166c08530a107060414e4827903a203c7388826a0f3169438582149f8b02c400b4db3865636ca6aec32b1ab93c460dc81429e070f441fb4d0f903a0c1447e46a18d42343a780cfc517653bee006800b01f9318e1e28f0098af30545e8826717dd313e0178f10988f1c947384afd85fe2bf261cc60d1df530ce083810315b12c161db83b511852bee57d8b05168604045764b05820a042456c4aff8e7e085a57dcb691666043c56e429d8b4a0a7410b4275960a30cc57f825d04ea2bea619cb0504fa099c57d4aff95fe09a46194b05960a30e412c827115f530e662b825b16412c166238c3904ca2c12626c16902b234ba58dcb1b168604345764b1b8222044c56c4b1997be3c0c5724b0b96323134627827d16152c666318b1b04ce2c62631c26904ca318a629c19f0ab214ca41ccc53107141d678683ae92631e542e34839a0ea24c4183883898a70c2c83c49078486314a40fc81f0616241a40fc81f05fe2092483c301120d3a5e05a8e96a10316941e8907f8b8e1cfc10c48fd91fa0c1c412507d8f32086283dc3db1ced0e3e2d283d1071d12ee2c284baa0f30bfc182882ca0ef0ed441a4b7b96f62c7c0808b5a9df3004477c50758602213a665c7f719020a1418783e7199537ae2cc8deaa0e703ac73050718026002c0be501181d6398a34ec69d2021336623a80b709963362837ce710e6a3e32836c3e91d3d38c65da8e311a6a126a835c565198207ba74ec5b707ca3a72834c3212081419e0d0824906e5419669a8de50411418e0b38210a0c31664107505f80b60952403d059100d3f6e82c8fdaa0bb02e41b2c163041104fe1b2813e96c72cec572810116c5405679790150479416e0158076a0b3) (ReplayFast.packedGroup 6 0xb742478d7302420b1e0318eb88527123c6b981210dc60484134827d14e104861b484bd024218246b987851f2504860908a5705260d8c163437584c627ca1b1c37514c20da425e84970dc21b7c307866f0c7217bc318836286eb0da425e849706ea2aa4307866f0c722a041318a7286eb18641b485f70c7a1f3465a87f9097a125c5308e890c1e19bc31c8a0c858f0a4c1b484bd092e2b3c307866f0c72282454442938526297c52a844f058d0b763da82dd21390b1e16383750c72184c5324375858e18e430985870af2140c1b48489097a125c4ec84ed14b50d8e53e826315150b1e1b484890be6293430e8267089e2e542088a9509da1f72149c2c706d21b8436f8a01140a27e42f98631091217bc3098a07052627ac1b18dbb0f9a1f3c3f3876b0cb2177c1ba89f304c627d41548d35066e1a521bac05f0f6a1fcc4fa89ed0216130a1b1ca010c3a27cc02f87b51d710a4e24485f30ff21e0c65a87d90f9a18f42ee861d0cba27cc149805f0f6a27d2163c369058e27e424484bd14310b1e52a82c706d212242f986451d8e19643e642c780560da43228aa70bfa12241638a8906ea08ec5d8828f06c6286a1bac613089e2b441b48aa7091212f424b85790b0e149c56242c7954e0da425e84970af2161c2278ac5058e184c2938ad0858f0da425e849705ee19cc1d286391dae29e465282c712e90da61b4812106ea43a455a43759ae6297c1b4c37508920da2251c051178511260908a570946298a1bac3690c761b1c3c08eb906d21b1c24787810c320dd42608697196a1d24224827d0fbb2a3c54a8a9b1b0a0d24516474986d20dd4363848f0c321e042608697196a1d2413e8a8f1aa62a523a4c3690892123a34bc6190c8a1f74134827d13de29c2260c3750be613044fc83750be632d43f382c113d60aa45d88d350c261d2419b8697140d27be6b184fe8f030dd42f98121089a2a84541846115663b1c3e68cb50fce0b046c28a13145e0aa41a48d3515720cdc34bc4ed0d2d1b1e1b4848f089a1b1a3a4c44913fd1b1e17b865b8c763ae2247c12114ad0dd60908375156e183c87343759ae60dd4567860f1fde18e45448a7904c21134500437586ea0eac1d28a0f0e9213fa1b4c121092e2ac46b98abd06d22afc307866f0c722a141318a7486d30da41478aa302422ac46b98abd0bee123c5498121156235cc4fe8abc891f2b043228ec70cb61f321b4c121156235cc55e849706d228544f78abf091e1b1c561448f9546123c3c08a9293fb09e413e8267150a27f46cd8a748f031e0413e844f13f927be3708d5c8f031a4c55185790b0e2aec293c50309da276a1b4c121156235cc55e8497006208ec69a839f07522a4c7ee827d04f227f45428527024a0da21b1ccb10581048609083628d8f184c11d802b152609f44fe41218dc21b7c4f781210c121e02090c9ef0d8e287c244848b0242125c214858b0b02280c5678a1d1416284250fc1211433125c4ef4a09941229e2508c1210852162c2c084b30fe6283e5078a6f04f229c2507c26304ce29fa506ca1104c6283a505c031055243642594a0984be2a5a501c6e120791b1e36389ef885204847c946c78d8e2a9c30487858dc21b7c3c0c6270bdd1bfe2c58d268d8f048424b861b0dfe2884363878f0fa61e04540866f1b762aa2337c6e10c1e0aac337478184f22a3a37fc12108522a3c1338a730fe63e4a363c0471afd172e3138f928a5734047c94527855204945c5436982ca031a1b1c12114b10b060108e7880031f343e58cb517920002090c1210a7a43a4214846b21d200ac1608613069208ec52f83690bee0d8c516826704f228a45158fef1b360aa451a8a37141a3b1c010852686d343a40908a5f0c362a3c1b4826704f229cc5408d9b15563b1c3e58bc9086228f466490dd155d0d8e874812114be186c2fb8b96858343a452f82c1149a099c52842c1824214f455682c121d21b62160c61b024218dc6648363086228ec13c8a391b360b0452187c7143d0d8e30d836286d32a3c5548279205107860e586fe8243048451281e1152a2b3413e826704f227fc53b8a870c6e3fbc6cd82c1158e2b2477e8a2283c3172c23081e1144a17d430d869321d21b5431e87cb17920da44fb826713e614ac86f89ee86d30da451245cb944a04843658a9d04fa118450441e1824243a40f08ac515a21b1c56941e1824207842fb8aad154a1b1c55741e18f021f3465a81e10b9629921b4c61b06d1172e09086c714d107865528a951596184c1a48a31004610540f0858b0b0215e42c38fef0b951e0630d863c89e71e0427946f5a02605ea2e5cac717623a9a090c5cb08c2048487487850dea298a3c2c5cb08c243a457845cb824243a45628ac90b962a1c13c8a948b97172c53b826715291bd62e58eb88dc729e41328a968b971b8416f8fb6824343a409085cb0dc6118450545cb8d5a1b6a090ca250b962a540908fef03c309e454341218b961ab487486d90b9628945638ec70f962f243e38a230f9a32d455285f703c2178c36f839f0af20ea41a48a311f9e008c355841508fe123c50c8dd700fe048415483f91bf9172e51285cb0d9e1bc43c28623155a18f43e5846114061914513827d0dea2a6a513c6450c462ab431e87cb140e1bd634086f494072a6413e8a02944b43a452f4785873e0e9487241e18dc2)))) (q (q (ReplayFast.packedGroup 6 0x10d45114a97886a17f254ac43509751c1e51c80d30e0d196e26c865a952703ac548c4d10f812a3e35f8d3e951716946734a89876e384c7e442ef8a160bbc71e4a878b4a0fd485187710ef2022464087950432171c06684bd02592a162d186e6950715142e2473b8e7637ca540c4d70ab929fe2e287a9215919c6266867094fb135c33846f7872a1bda53dc3bb20611fbe29885330d5a06043f74a7997de2fdc2df8bec94ef040457c45a986ee16a253ac05500ba3262539c1190e4f1c9c2e34a718022002c0614a6f8b6610d440947998f32085a532c3cf05f641ba531c3d106063c646be4a6187d61f9252fc4cb1b15296e25f90ca94b3061c2a1829c94af03ac67c4a558de22fa2515c3eb145529467b084b5030229363398c7e9487155c69f4a3b878616546ef8a3b07f129062db8a3f990e3e7475b453589ca06a429a4a3d8a863aa251dcc3d143a3b0251cc5a51af928de1db80911e6a42b251ac6ed13ed0ac62b782b11d4928a63768a28946710d484d49d1850a0bac64f89d1056d28c614280a701e638ea319c3b70c66123a517cc8118dd28b626e8d3e945716c43f28c89044119b6336821689f313e41014a2987a62c6232dc1550cb5289e0c38fa485631e843a142a385460ac41d74a2580e601b400b4a238fda34fa510c6bf034a3e8a50fc61b1b81105e0108416943b01fc0178c889437321c2f4c397041d092e2f483290bd6178c1254a1986123c147284a158c9218c42f746898d1213f435543fb98222dbc0848af6822b04541fd82049427107405d8498899313242b38d3c8a3b13642d0851c87530ea41cf812106961aaa2e8c59309aa1742508c19703422822507c5a515fe170a2a6c0351781086e02d821b06ce331a0ddc377203105060148051027206ec2a6817a827b04f40a0839707f128361e883b7040a1c945998f32840305341004a0b80f635c214cc229053128260528fc48fd702b43f548979d1a005c05081749127224c44b49d18c1e39fa4e5c00f1a851a1e3439038912f272c4e88541112d281e267846e940b0e0c182838a94070bdc16a4a0186160e2a4ffc3091f1924c625e893093eb0a144fa40e981d2398a4fec3291bc510267578409091d27ee6df87b885e30a1418782f093ef0ecc4fb45fd99021fdc63785fd219d27e617b82f093ef0e141fa49f587d637ba4f9c7a91d5d27be1c78c910592338a24bc5b5092d123e1db848e93db0c3415b49eb87c236e22efc5a30bbd22361de8fc68ff30f7c75247e784b22fd23eecb0917ed1f661e18e228f9f1bb47c743f187e2427a3d1c3d919c9125e07484968f2302240974785891612245a44781879e0fda3b5cbf91686303a3a6c0750261091e1238790875704841d5839f061a0ae23a4c3c31c71149e18685268e7f0f0c1ff4735876e432a371c3051f191b1e20483f48d33170c3d48dfe8d2f1cfc2e1468b87b642da337c3e9033a36e232ec6a70aca3b6232dd01b09f31e8c27c4659877e386a31cc59b1c9518de2da8c528c6b01d40f746338e6a080a1b6c32907c20db230ec3dd19c517f60c086ad0a6d17d660d8c0309de2e4a2f9c0752111177e25f85c68bbb168c86745cb8b2613246764581861a32aa295c3e51ba1149e1f18cf68a2b15cc1fc44c18de2306a24ec5a507ae426224bc3eb190d10161df8404891f0f4c1fa4453891a2ff2224c6490c9a0bc2221cccd07ce3372220cbe115de041c5b5441187863ada160c5fd05810eb61d68b9f0a2e301a1d6c5150a262e8a1bac369171213b45c7436989e213bc5ff4363982a2f8413c8bee85bb16442e642938c9240bc3344121852629640908bbf05ba185401c8fac85bb048416e80390c2a334216ec363024243445df833709d6115c22a844106d227dc54b8a9515362a442fa804105ba2a7431b826914e10da6090845508ae43441b4863714be09f413389f286d3048422a8bbf19ae0d8e1b1829314b10d8e2298120858f17cc31e8fcb0bb10a4e090829308b6048486882c70c6a12f41b442c786c60b1c31d812119ae2efa1b1c293097a048430a86e10dbe111c2958121097a372424e8a0f058d0b763408d4f1a1a1a62163c2930242117452f4293858e048430a829305ba27ec6b9841085bb0a4c163812105ba438c541827715210b7632d8293858e0a4c09086151c6a2adc54c8d730c7229ec56742c786c610a425e86e102421b7c30a852b1f12048486882c721d610a425e85cb14010b1e31d82c70e990a4e25e812121a218542c5858105ba0d8c1d68293140227d420884b10c660dd2208c9f5140218e41ba429382422ed432983ab073e0d8c15e84bd0526104409090d1177e00e42c585810752161c259867d009e047403f80fd00ee334c62684379b26050a149c2930823111c09043ad824212f41d690d086c712f409090d106c60eb66b985ca86c7048425e849d1b92162c2c08363075a1584743846c875b0d8c0908bbf097a12746e48039073e0ea42b0846d20a622345288a5f04ce29321b4c62f1f250d8e09084bd093a37245df86150dc2162c1d685810af21a2c2218cd685bb0b7409084bd06c6434430a83691ae6189c149436980c611b431c86e286c718ec16e8063097a0484868843708d90b7603184bd0242116422182dd093a32a46e442dd824211641634293897a3e4a090c369097a123c14984ff00be) (q (ReplayFast.packedGroup 6 0x299c01e8be7021a041c5a58b6f0062015c55d403d8036001457b8d5f1e122dbc0808b4a8037010401f800515ee0064600801b1722008c0298d5f16de00f40338713199e117c2258c19180e13bc0e4878717463dc4613405397ce001457b827717e901060028af717ea09cc00d8b91003230040028af7182201045fa8271178a00fc0118d5f1e122dbc5a5803d00f6122c03387110e2e104c04e404198222bdc08983fb1abe2f9a01fc00515ee006c5c881cd17e9001600c8c0100362e440118a67156e014c5e28cdd058600fc5a5800516de118c608810500822f9c6cd8c2708a2282c603404196de2d2c60880191802122c1488e7b0e321e0c6504005807e2d2c5338ab7178a357c5f38461052200646008111000a078a01fc0191802299c55b8bc50c02014c66e862d1ed60f9c1aa801b1722009c01f8d5f0fe60b9408e82ed08a201dc6038465032e30645d18049008100fe5b7803f039e078e2288c06839f2e8c02180191802299c55b8bc50c0218b47b5835500362e442148041038f119460c4041875a1eba01fc0191802299c55b8bc50c02014c00d8b9117ea1144603804103c6306401f851a80831e6c10d403f8efe09ac5e48be70f8e366c613401b8c5a00645338a690082143c11d801b15ee11940298f6b0052114460c8cdd07ce0eb409c81df094637641b08017148a321c145857d0ae615fc1d78087040e225c1a380ca803708ec60880191802299c031801b039e2e8c01f805f178a15341a48bf500ae30ac0e383fb0bfe019c3888cb5082a12242458c231d122d2a0e7c62d039d08ee020862d08c62bdc22f844b18320eb40e7c23d1e4101060e78af717ea0104603823b09fd010600c8c01039e2bdc00d8bf50c5a10a4020826f21663374790824f16de2e8c72e81c70e2a117c0f6853710f221a406984cf101509be0e78af7047b2fd411dca6714d209c413b8bc517ce00d46788ec305b60d0c64b41cf80a600a466e82c3039e04e42518451002e03fc06f8c0700f22dbc0238d690859073e0298cdd058618b47b583e714ce2adc5e28465183200a45fa8ba306e2072c197801700f2118c2288c11180e01240e78b6f1abe086e1358be6839f0064600842d0f121e2c3c68cb50e3a333c6e280d9097e152200cc1cf15ee006422e8c1e803300645e281cf15ee09bc5f3825d00022f5a00cc01904360d24615421b858e301c30d81cf15ee116c60c821b174610c43c787d31b79086e30a81cf15ee0b1c603861b003200dc5338a69027201440ef8cd300f218f45eb8077047608f46e580ff1a160d0c1d7836704363bd45b782c31ad50b1e0e7844715ed073e00c81cf183e017c5e28bf514ce00dc1638ba3157a115e1328bd6858f00640e78c1f08b2306402f8bc517ea074c0318a67030207b41328bd70a9a015c3e5827384ee2f9a02fc27117e9006602f8af70032307c0e7c27d17e9017e02f8bc50032307c1398bf480bf17640e78be71d0a308c30a8bb11696017c016823b051e006460f861b058d017e246805e839f006460f810b84f22fd202fc4571821006625c86190bee2dbc023805f17ce2e44085842914ce117422c8af71832006413081cf17ae019c3878bc9085a0eb402d84ad17ea09ac5e2405f88b2017c22e8af680bf30642fb8b910032073c02f845516de018c1fd84b9007a019c3878bc91a0e1e1c5eb8d4d184d017e5c88c19039e00642fb8b6f007a018c02f8ba300ba016c6038bd708aa0fec6a8405f972230640e780190bee06040318c1900be1114030405f96de00f4031805f08aa301c1d6871587f61c523e5c06318322dbc7848b4b0202111429b83ad1016115409545f78bee013c02b8af70f962f5a2fbca670bee2f142568bd708ba2bdc3e5c26517e917de2fb8bd71abe2f9c22e826d15ed186622a8c108bef097460f845d04b62bda2ecc447180d12e62228c0688c3118c608444d84fa2bda000cd9b184e18645fa8273178a3a14611844d08b6113c2308c01180e30440008a1e889b09cc5e28e851846366c613844d08ae43245da8ec718222d2c14787cd091a12e42ec444d983218ec600844d180e119c30d81290c7a2f5c6cd8c2717ea09cc5e28e8518463b1c3e687cb196a2f246c284311722128c5d1444d889a30442fb864597ae18f61338bf48bef17dc6cd84ff184e0b0c30c8a4b0c7a2d2c3e587db0cf219146118bf51d1209cc5e246b98d720cc41b844df89be1fa2568c641203917a610f821d0ae617a2567c6ed11352b366ff87a914792b2e1db851e959312f47fb4ac7876e1dc43b98c810e4a31bc0e28202958b19cc5564ac39d56383a254c57f09510ea636f83a88a3b14fc28e42a382420a8a509c59b14251536090854c95830efc7dc437b86f640b255fc5a519d512b609084ac957b04846da4abb82422f02251c029094514d62da853495730f8466a40258c02009255bc1211a3d18263049022956b19946e144138046104a559cef91edd1a7e1f3869e95630f1c5864aaf89963a4c02281fb03f210fc5048017084a33ca556c47509963b32348c3310d212aae26e854f14652aa60b380be954f0f444ff4aa582da2ed432e46c78d8e1712551c3971d3d2a8628582c91c791cd61db83d10b4a1cd41fb81051e2d1c1e0498706953b0edc78d44a98b0a12a42984a9987a62a6254dc3bb1d292a6637690949447) (ReplayFast.packedGroup 6 0x2c7e1c285450d8d2b5e1d983d3097e177c54c87c306061dec4fb887c87d716d430c86451f562b5c1d18f9d1a1503be2da83eb190e08840d480ee9123168c2ef85c5138215144484b1b98f22bfc55e8921124e12fc48a83d30b460ecc18586f886bb090c1ae4b178332005a586c19902ae07a257fcf9b15fd2c262ac8017144a393257fc165117a38dc05380170346156c0f44059879216642a882c700b20fe2558c0a715612bde7358d0b0fd12b5e3f48e6a8c8b18643224ad38dda214255eca1f1577397c1d08e61033e03c461884b91c891c2e2d2870b14712ade009800b02f51bd601486f4955f2294551c54513c12a8666f81dc94d32d4c0808b7494cf2d341578be894a702e400b4a518e560022525c065070e076a002c3eb050a0f2450f80050bee03bc6c98fb3190d00160ca8157000902762ca809c947f0eec1024707897e1c1a30bc6410cce1a9430b49fd87ce27f2515c16b03d1287e1e4905c941b1b3c0f74437814e15d421b8c3094171c042f047cd8b6e41242cd813d19f21f3450d444d878a07dc194819d07d2398c7978c4d089927466ac8e5084fb09f458b42a7853e0a9c1d749bb82c602e486649998b2a041a277c59509dd25ce1438fe4920f0f241b3476b86fe26ea0e7c1cf0ed5225e0a5814d133121a625a84b71f5210e423d869d1986424a405c5671c091fce1e383668fdf0f2452047e988fa3ec21abc30906ad1f9e657877d1a2a02a47f285f68e6b0e04483458d9f3e1632198c37f1dfd040e50687350206044484042a3993e0adc4e8833105451f9622784b48fb73904126805b1b551f5e3fb8f5686cf16546ef83f9005e01fe1f4836700fe1f9212ecf9b192a38dc0b28575014e364c12e83a1028630c23e6c0a91b250d6e1ef81f319021fdc1ad87688f970c3468447c78e821fec7598eb10d5a06044f543658fd60d9230bc2330c2d1c4629e87108f5f1a9c7f446598d4e1962348c6910bdd1ade35d86b70bdd1e6e044865314bd1e1e2db80eb099635823c2c4dd20951e0e35f89ea8eff11d47714461879e118238cc43508ea131c54f46f38b36134c0fa84750b6629bc509858f01c2039c324c4e5002d13861f285b50c9214aa229c5a71dd105c62cc84750cd6106426384e10932284c05d8d2f08721fb202cc20702e21bcc50e8eb700b2114a38bc4c71de11c563538eee8e27137453784750cd6287467447119caa3b3205dc0a90176005a37bc41909a6431424c46a395460832344c07f03ce3d0401380168a0b28940f7448982ca22f471b87eb034601a40f3439f8dca1b9c35686730911057e19087ee810b16d46fd84dd0b3207d40428c8507f2141410586a3072e0e7c20f86890442020473540858b6a13740af81710de6021473580170876114a379c5b509ba16640fa821f190e286c73583a51af504f6078813c8c93287411046459f3634ba31ec16503d1186627281a902ba369228ace93155e07ec0fc8a5301ce145230ac19703421faa2f4c5e901bb038c06e45cd9cc6173406e460187ca3d322fbc3eb01de08722ecc31d05a917360718e5c83b305140b8815f03b206047ca457f87860f9451f457d8dda0fd22a6c181204d152626a8d128a2b109400b44f38a2e3aca277c3c918ee029c1fc80b9145512e60ab8c30895b10d469f86c908d906c619481b0891310d46ad8ad488cb16542e6446186063d1a22fc14503dd116e03a812a88b301d40f54457886a2942229c5b51c190776032838703b911361948fdd0d7a36e2225c30112e510c61e98283076a1bda20bcc6916620994630441399021fdc55043fb8bbe0eb63d48a9a84371e5454141cf839e086a1b3c5b11fca088209ec5b708ea166c697813d074a0e7c1108c8907f104f60fa813d0b1d0d8618186f886af0ed454c43478516021a1a1c343163e096c622434384b2099458142ed986e09c462a42e5802e05d40bd80a720c10b6e01a8ec2858f0f2410742918d6628a2123c04b048e341a139c649201109be08e8f9684d70824105839704bb15cc110424f87662a6211ec4d3026508ee1e38e9684371e1459f41fd87062c6a0f1c0b50b3616dc0758a1a83c3132c05a8f62839f1dac3c2845283931b2451141c7997a3a7418a41138ace174a086c5b71ac1042e5ec8bc704ba3082083c567216902762b490b480f72dc453b8b4c80bf13742a88d490fae14ca02bc4dd0aa216cc21e90d680a701cc0f740418aa228b201fccb3212d00f61188f0c80630d9c1b083ae8047005c1458d0b1b22094200dc13700861bca00cc04300f6367a002c515044100060028c1f0002042c5f34001800a307c3228005183e2fd4000844c800b00145eb80190fce2f1200cc01b15ee071c018853d00362bdc2288c071b6200145eb801918022fd4011850f0a6e34143c4878d196a333c01e8b91069204e42518c2b1c3e17fc2768417169500f627790d48047006c57b8463000a2f5c2288c070032300401e8b91004613cc615402397ea0744608800517ae008c12f8be68047006460084ef0046006c57b8f091d0a1e140fe85bf0d9a30ba01ecbf5000a2f5c00d8af708a2301c3128db10c120f1400c8c0114d20d2461584ed03c22e8c7488dd91b2a3b72018c01b15ee14f4228800517ae01440368ba3075a14dc1ab8bf480372fd422b8005800a2bdc00d805f1789006e00d800515ee))) (q (ReplayFast.packedGroup 6 0x97c76f40018002137427580590a1e15446db84351a7e28cc35f80491836302412a878d199e151c0e08d4502221bbc5c94255885a341c215804717b218845b882e7185104463c68ccf0a8e07445fb404989ba154469f86bf146610d402b84eb0a1e18dc0d481af183632f4604825517b2341c3c68ccf0a8e2fdc0e881d31726405c57c400180b201242ad852d0222000402484351442016441585a50302214442083d10f320edc40d4111809210d4510855b0b6636dc00080fb033e18dc76484b10b0a139425e84b310a203c45128faf10823122000c0490ab6044400080490b66016421e8435208614cc5e284e50b1e05f40f4458f817a163c79b41119b6e01240d1819900021a044d98b8b015603cc5a684c718260c6c0888be88d0301240008435098e107403984688c4707e47ef458f805a00dc0f34001809210d4855804900b20004296ca3309ca07b40f4807302f9146e01b817c896312c47a58e60896328cc2c485870aea3b2421a84bb1a3612ac03981eb006a1f72000c5b31b6e012402c85b914d629b4000852d1e3e066421a85b3208611ec23e86b7172a28944d9842108d500060248db7033e10d40d18199030216cc8218d3f1ab6000425e84bf0962293449240019812000431181810a36163c25d80f900e61a0432086ab0dad1a06369868d08d5163e7f586410db5146e126831b17b22fa440f849d20f2034c123404980b216e40bc88050aae01642dc8049086a05e42d9850f0d7e410c5eb800106aa36dc60d8c090c4610ac3c4878d196a1e4c28d86b489e329c402a805108372d145b5810115dd04d609a8b66832312fc4ec8545113904d65a0810115d5012621a85b30b72016482181790de2306c5c98c09009211fc38c8a6f05ce2f646838789196a04d4601841b0d5630b427889e4809301642dc84350de230240bc8b931836143c2c78ba5026e0714024842d0f1a1cac0c88b491121163e02c85b90b3a10d43788a6b14da306c2d9904300f61a046a281b509ca14c42c7847b172a332403b8af080f729c402a805100f5267653b8b708d0332f44ce85db939a151444d451b8bb61a0428d8c2d0d1a300a402c80517af1bc45c94bc39a4240fa5c5cb8b0156005a402c80510ad2cd65af8adf02022cd2590c46d08d22c7e3038426952f0a2415e49c58792005c3248163042121061c1837d1081264e2d2907e9263128c23447ada0861eb419a8bc2904b0c0c43d443b97ae318a112c4bf13bd057e25f89c4810b0f4c3db87c314ba1dec2be4059810a155c02c815f044a21441e9882b10860ecc21d83f506ee208c425443b8b462a5c3b84225810a155c02c82250876168c2ab86ad0bba20043ca85c7097a20ac70080cd08ad089604285570449208e21a8a20844b016441282250d5a10ee79d9055132508962d18e011d660334400893108ad057e55e8085844a05cc75a85990aae01641e480851a2a0fe4172843b0082168c0b984dd0d7e16cc7298825104620841e9837702bd021611285570109089602c822515632034322c54510ad089602c82250b4617143db87c319021dec59080cd17f2155c7cd86450d7e0b1c0d981ab163d19165fa86ad058e0604758882a858f14dc5f3843b15620b1a112c6451b4e01642d18bf50b8a1ab43e1877b044a2fe642883d315ef20344fb8842844b155c1128b8907922bdc82a8210844b14d42da83c9044a14dc72a8be7074610ec3248211010e3c72322ce6500b219142ab8bf50d5a2d2c69f4bf5963228a41ec884493270f240b288bd13252f9e2ba8d9897af0e9c7684bc58cce19942f74b8b9716005a5e1cf2f17292f065418854976b0f4c51a4bb19d862efc235427d84fa105a5d1c6c3069d2e7e7858c62972f04847c14ad78cfe0a4c56b496187a60f744b04af782de2bda5c4c0a717112bde0d781a915ed12ae69784e50956426a3d6c7ad005211aa5cac63f0c8217ba21ec43d0d7614da5c8c43b08ce1b2429b4b8f884642fa5c5cd0b1ac92e2605c8e6a96df161c8694a01871228025a1c577010d2b5e14482be933b2b5c4ce4b178976426a529c1a51b510d861d9836083770ecc0dd49db89ba28ca4d9c1a3162d264e1088649814e294a2fec5b31a81016602c8e530aae01644d98b4313263e6c63c85b90bfa19244ed8545098119262dc85df0f6e1f0c640877b18de13040e58a008bfb227c2d985a5097e177c84087b701a621f42fe8ebb146210fc324499398f22d2c2ab85b307be16945a48ebb0ee21edc51a85df1506264a5a5c3c90aea139416383f9017205ea5a4cb31097e227a598c5a51662171a5a1c0591ca626cc02c8c791123224459fc7b7152b1fdc71e86731d661ab46408eb10302142c0668a94966706047644a95886a361a4d9c059152a31e457f855b0b4a2ccc4cb83b3086a28842fe89b30ee206ea599c5a50bbe2cc654b87b6963f342c3f48016952b01642ad8c7901df03bc28580cd15292c6e5868016952b0f7c4e384bf0bbe16cc67287b70ce62a5475d40ef99021edc2ef89c680b32c6c49789d700b239940778f9b163e32f44ce4b1f8b7226fc378837717ed03be4eb80ef163e03bc02c8e6507d62676444899d0b462a0c3e1877b12be0c0c6368986963f016463c8ad795ae2cc44ed4ad787660f4c2d18ad7163e227a598c3b307a612fc2ef8a990f860c0c3bd89f710ed) (q (ReplayFast.packedGroup 6 0x3484275804f0d9211aa119c4a50aae000402087cb00c20f0471183ff07420e8c1708435097a029c78581731f763e6c1f58aff058e3e642318051146612ec33982330b1e15141b142c7886a155c7cd83eb08d61b343649087058e356c17981810ce614c2252c5570002010403083c107fe0e84785817307463eec57f8f491f3201445c842e187823e6c1f58e2315fe16cc3e58bb7041e0a4c2ba857720163f6c170843f094a3e64589458f81b2258c2c28185121108ce119870b10f5161606c8c7f121114c663f823289d7348402a8f38887715d421a8a331a7e326435f8fda80c331e42ab8061000201043e583c108760aa46ee8bf7178e3d7c12c8bd88877000402080611fea1f2c1e08aff1bba2d3410790cd0aea28cc7ed84a3133901862ab800100823e6c1fe83c10876029c15484eb1e3a10fc03081b31ad90186154808900020bdc3e58f5f00c2013c5714061887e14c40308f6100c612f408d85338e461ef4215453180a22b8a275c5b307f20d2c1a885751e1a1b0c21f8530887700041e0820f0aea2a3c00083c1041e15e42bb8575219a3e6c1f58aff0b663e9c3e581f509d61aec299843f05c23f6c80582931a5210ea299caff1f360fac00083c1041e43342ba8cc7146513ae2ba8be71c0614c2020cc79008105ee35f84ea8187416477d817a8083030c0008df70081143615e860f056d010606180010782377402044eb8dae1b6c30286ab0bd61a1c79086b889c72b4423d86b68083030c00083c10082156c4dd8b0d1ebe2fdc5ec8b09014e083c866857500f2077c1328af8808316cc06181f509c613742a88599008235e456886b7051239b432844e3818600041e08bf71696155c5198f5f17b2099457c80511f31125656b8d29202a19fa248c4dd1695030e63c80c2886714a433f8bc5152d030e0008ca301850ba612481b30a190b962c3868f075d08e62c58ad484671e8c48c40c38002030c1e08d150b3232b4324855113b6010402d80510d922bc20c8c0170c92021a079c2870fd1030e11982550002030c0fa83c10b6603cc71186bf20420bdc4868b4b0b4a171c3de872305ca06443688d3e83232bc469b84ff02420a7c018853a81e716cc00081f5078203cc2ad89bb161a10d45849043014e0a1c3f48335041e43342ba857900f234fc1d781df0d92346c1fe8b0a81e716cc11982550002030c1e0890d169616942e387b70f7a320439180f307fe0f2c10b8181086a0b82079c3c105ee0b9411c80f303222b8a11ccaf1047234da172c0630dea391a170c53b0d9614ca139c4e30d1e3cbc2f74255897e25d20c8c6c903223b0a119c22501861c2c497422f82420f0414f8dd28323351476440f399761b44364862d20be14da06cc5a30b8e1edc6408a391251030e00083c10b6a0f9475e82211f3a2e240d490cd05ca00d4061828513d9030e00083e50b6a08845c490cd07823e7475e81a905ca00d40148c871cca390457140798ab228ca02cc14f0a8a2a842e140498dda275a000c9d70dda0002012c4dd0aa21eaa00fcc811d6100064eb801f009200047d38079003e009402480011f4e0a141e280590571009600f804900023e9c01280798cce011a012c01f009200047d3802500b308cc023cfeb0e3100960008049050a007c0128db7078a0a3c5e382bf01561c642d98a6d14d60cdc28782e305c20b7c83a8bd9007610fc6048b9d0c4a10cc248878909d6300a012c3c51935007e0248db700023e9c5368a6b0eda0a14161805903220f1419b850f0b72155c21a85b3181209543c4878b0f1e1d2c38e87d3003e011c03c802509ba383469f8d790d5a15dc12384bd15aa326453a80f305d241d2012c28500f216cc53683c5066e167401282330cd2192c2a38272804b0a3c5e382b7004a1254601407997d208c47ba8bc704da2be2023c3c505720af4791823101862dc403c804701b1007e604828f05ee16141558a67178e007c2fc8025045e308460185f1172a11547f58c6a8b0b30941468b951842186c6dd45478c4603e2065c3290d7e0f9c5298db9069e401406544eb8e960092024c5570091098e6a280ca809301246db8bf7086a2884275831b1c92098a275cbf70db63cec66e831b04c72f6412f8be8809336dc2c284eb09ba306c28784351a7e01245198c091b0209545ec878d199e098c2a34585832236dc5588c1a84c7098c1c48c4884c730841318ede835f1aa45c7419180b206bc0c886810b0a0edc08189251d2a1c943dc85de835f32f40c8805907a61a0447c83b70c42016400081910d0223e41db83d30aa21a9c26e858f1e360fdc0a287731466142439281a9035e107c6878d0b002e34bc7f146818f5e0002258c5df124d06462588103032224ba31bc30b07ed064665e83d309620edc0c883f7060626020c8c1910ee61c942588c71028a343c04480011f4e0f1431b855b033e3cb421e8bc50bde0a2464946378b721bc44f28fc9104a3b7a0c8c4b1076e0f4c0c886218f721f0c392877b1e860fdc181897483230f4c25883b70b1e06441fb458f8606177c4ba41918b721bc42c7855718360644215458f8ee21fdc0cf85dd0d5a3b222c2c5850aae2cc445a4585897e23aa296c8b31472232a258c05911f110ae2d185c685cf0c0c3c042478b462c8a088c4bf0e15012621a8c0906aa34fc519836b17ee2f6431282470586) (ReplayFast.packedGroup 6 0x36203bc41704fa2c941348c5a80ab2b547a48293084e372401982be807300041f28029196d00ae57c8b4d021e304a014c5570002328c00086eb078200ac0668029007216cc21a904300aa018c027808300ee1c645e28673037a10f203bc5a3052634cc25e85c714e61edc1808c810a16242a02ac02b007210d401480010782015438c84c708da1b2431f84eb086501560158039086a00a406680010dd601041e08c4100aa40847af8b0b0d92190469f8ec9046613740c08dc91e9212f483c892e80ab388c7af82c68073000475e85b5005200ac1e0843501ee410c01c826f20b601dc15b802d05122e5423384c70466178c128825680730f9402a84351d7a07dc1e082e121363b242ba85870d9212ac2358039039100a600086eb0056033417b819300c600a475e804f01fa348421a90211ebe11f40d4871903f60aac81f85750bfa24ba0fdc001005240847af86eb0056033417b819300c610d475e804f01fa11f40d483c11a421c643398cfb057e3b1476481bd830231fc49741b3981a2fb41338bce8353168c53984bd097e095454f89251362090c3398c7f1c020d645e540298056064c027806300020ff417b80cd0782416c03b8efb005a00a40fb8e6503521b3436486410c7e0d441398d3e835310d43758467097a14cc08c4193800200ac2d984352086064c75e902120a207bc7af80fd15c607ec217822e80ab10d42d990430e32131c7a4846d083a1b2431f8d3f1d922f142ba84e500aa197c5e14193886a16cc000802b078206a416381931ebe3e1c66d8d6d16de00c20d4c001086a16cc82183fd00560f040fb8e65044206a47af8d2f15e21b245ca8d3f05120b941188ae282ef06f456f8ae703a22bba015c0010dd601040158ebd02ee0da40d941778dd629bc2d18177097a171c3db8c8106d20dd629689df13021c1c497402b94de10d4015800100820f04711841b20260dd41f58f8b20b6426c53884bb05262eda20dc001078201040158e231ebe29bc1ba8b0b15c60ffc56e86cd0d920e8453890251d92331c1a743758a5600021b4c301130107260198421046505de21a81c908d900ae37582f7005605dc0d9c07300da018c21a85a30366426c7fb84e5097a289468585c70f7a1c8c77b8e3a836716cc0cc89b31a1611f471d84b3011212f4393811a82ef00ac810800107fa0f040f681ef03463d7c2d9843520862bc45718b95006a10bc7398f2e805700041e0802b02ee1afc21a8a6f1d9234fc02884bb1f2e1ed482d8293208905de01580010a560ff437586bf0b6610d47648d3f1446410c0d984dd097612f43da80d91a5233545788ae3177e0b6c355837517de2bbc1328bd080570da47af80010a561bac02083c10b6610d453783eb0056416c0288537213638347fb86c302ee372425e80d906ea2fbc36482ac81b303644bd43eb883629c402883ea8837404c7cb81b507d7426c21e8ad709750da67af80010a561bac02085b3086a29bc8218af115c61b343648b9505560a7c15485371a7e288c3288e3b0302351427284dd02ee12f422a8673002e2cd42c2836909e10d8e2f187d085e72fb45768265179d0b861ff8e2307ca3f6a163cefb15e22b8c3648ec30a6e2ae47ed42ad982a099c5e8424d87c60a141e085810a1a112433442339bd20aea09dcd4b1a0903ce65d8e411c2e09347248f6480c3169434b8a38808331e402086eb0002101c02086eb000201847fa81730f960f0457f8f9b1bba100c1d083a31e16155c21380f31fb63b2451986b70aea32b415482af217a0b1c32840f380020f0403080410dd6100c1d082e10f96377457f88a90aae3d7c17b81731fea07d407984bd02760224154823300c6046c38f872319021ef415685a30b8504ee7af80010782083c2ba8a33094604ec2a2841a85c33f0c10442c78d8a415a156c5bd0a8a26fc6738928846722a409d854500ca04fe1a18b10827701944df8f7712f1018663c80410dd60004030840681e710d42ab87ed0465018602086eb00020f0417b830d00c212f42ab84351bba3d7c07980cd02762af44dd892f1c5616941e58ddb00c62ec4571413b886a155c2d9813b1fb6426c7068b4a827710d42ab85b303ea0f041f280f1044215fc78a8b8903521eb486640f38002155c079813b13760b8209dc0010b663f5418685570dd60f046ee8f5f086a07d409d83a5027e13742cc8cef09c634fa09fc5b320862d2c84d8d451a4a08241fc82a91f2234a435586dd08c62b8a09dc5b31faa10d42ab9043061a07d41e0813b09ba166402b8d15195a030c19a82ac827710d42ab85b303ea2d2c09d909b21ae34fc150813f075e3cbc2c5867f20150ab6805858b055904ee2d984350aae410c0fa82c704222adc09d8cc71e5e426c21e867f09750b1e21a85570b6615d47c890d7092a34fa030c001061a018405c80a71e2a0b1c690855700aa10fc2d9909b1c1a41445a542c78aae018405380b9058e0b865868b08858f000403080a701723c5418681f5092208ce2d98435087612d486b80c39cda19fa030c001061a010437583c100c2083c86685750aee16647fa80c30ab634fc35d843515aa01e44988dc915ad018600083c1041e433457d80f30b32326437a8029087e156c58d404180c200042038c7900c2000402081730f960f047cd83ff07d60e841d18f0b1f760b842ab84350466))))) (q (q (q (ReplayFast.packedGroup 6 0x165c37b42f3801e0d92176c163097101de23f8076832714a40c942e5868a2e5a170c6df09bd0b6e3768408858f01244f442bf8002279a137c04f04dd092e1f3824a83530f443cc414183be050203bc049035201dc15f83d30aae12f40e480cd125e169410c8747058320041cf42bf8aae12fc25e81c901d6000441e883307a609542d1877105731fdc1cf42b78f6e1f0c20990b0855b0edc363425186fe0942155c5a50ff61d043dc8eb31c7a3ac428585c50d5a19cc0c080cd0e2101de2ab80770b721bc40248c1b0503247c72985da80ef01dc0d4425f87be097a13ed0bb1359097e21a85b319021fdc10c8217019a060479f87ed0ce63dcc29d41199cee338c066811880ef057c2da84bd109e03ac21a80771e7e12cc3178557095106a6024898104be06a42d182670b8d09ce1db8c71038639d212fc5a30b8e1edc64083dd19c21ab412f826996663ac212cc40f081a282a0d4c1a904d221ac840870b019a20343e7867304b109a60d4886707ba33944c9870b0ce6033412c880884cf1f0c3bd825a84bf06a44904259899e3cfa0d4c04913ae097c00081a9107e0d5c49b41a993ae097c00081a920ee096441a425f93ae03ac6d3826707a625a443e837f0b46171c3e1877b091e097c0da88cc84cf22a44eb83cf01d6369c4df85a306fe171c3e1877b146a123c4d181b511f1099617d8870837b0a0c0de425f93ee257a12dc2ff1da909561e7825484b30bec54c425585f63e32128c3b7203108fe26d85e083f7133c0e4c0770d76288a0dac5b50c3206d405680a101ba39ac10f41b58b6a18640da85e91cd603740d941bd877a07c4190873a836b0f1c0b78208835300046db81a9036a0c640248be8835301240008db703523bca0dac97105fa252a0d9cc8707462d0c50d41a99d060c2449a41939a5228520bdd0a9040904ee5d9823f17d504d61f1830d050a0f041d582b91b8e0eba03dccbb00f6426a07ec3d901f904663398f3e821740847c040018002217202fc5b300ae017a07ec3dd106d017e790805e8107090c5e8407b9976421203bc435008a01da03cc8212036203a03bc4350b663cfc01487ed0185015657c8bf704ca2f62025c3df141d01064d9807880572f445f0825f17dd00a621a8c98800300040148df70aae00aa01dc8630a8a23c2015c029000200ac20340398dba119c041846c805700e428780770056137469f86bf0d8a190435b8f5f051210d4519804108c61154284813915c60aac15482db0ca2197425381b5115204d401d8065085a2ba45798ad90f1232d416040418002010403b80390056137469f86c51fd2012c51984350c821adc23d86bf1ebe015c2d983c115aa12cc77d8d111fb62b5c761865d08ba04ec0d482251655012e01584dd00ee00a401c8d3f14661b147f486410d6e11ec35f8f5f00ae18ec17b80411892012c23184550fba142416d81390cba01ec0da404b800201042d184350b6600a41e08ad50966033477d8d1115ae05ec1138a73023212fc12a8281048626c2015c03900ee16cc0008029051e143c01584350c8218fc82185ef0216190c02a847f098e29bc5e2819301fa1b140d9813f055206a45978b29165a2c442fd8661009610b45e487d4827f04fc1a182ec8367131c09d41a98352099462e810f16a506a6633810f16b504ee2df82f282331d3c3a98c810e12046425f82551472249202ac055007201dc32085b3086a410c31f85ef08f6118c2598efb15aa0104688829308ba04060e789de80ab00044f280770c8216cc21a90430c7e17bc23d82890052042c1e0850f00aa11540d486c503660aac1548651094e06f408081c915b62c9c5948b2d162204ec16041c995d213b457a410184ca072408084ed14d104065aa810116ed07265b9810116a106f65bd8b1d037a13b45be810116b906f65ac810116f106ce0d981bd027e072412c8b0f09da2c520e4cb0709da2c020dec27104ca30ec61b84ed186906ce62181b30686096c58e41b398b231542768c5083531b5c571834900c707bc0bb88a8805700e403b85b3000200a421a863f2086042c03184c714de2f14015819388ba013c690849a8057131c014802b0fb905ee1328c5f021e2d5a015c2a9005503f65378d3f09d615d47704063800200e403b863f0c8216cc21a90430bde01041e0806301f9042e0798f210d7e0f844f5817a80c7168c03b86410b6610d4821863f0bde11ec17b806308c612cc066822514e503f62d1847b05120bdc02a84bd0b8e1edc640837480ef16cc01c80290db61b7435f86bb1ebe10d407e86a70d3a3834370847b021630fc0398daf086a16cc07e80290dba1b6c35d869d08f61b8470680010d7e3d7c03b810b007230fc03983c108060f2c4d9806305121ab417b8f01055a16fc2de8193019a376c49741939c76402c044867302361c7c3fb86e8821711ac4f884fc81fb01dc01486db0d7e3d7c01c80fd098e29e40d985bf055903f621a80290db61aec35f87f50dba16cc02085b90b3a036409082ab053e0aa430983491b9217bc235847b0ca2188c82b8e3b144a3e2c5bf88a881b33c0406c82671ef903665de825917a5020e016861080ef00a436d86bf1ebe1b740418ad10d4e01dc811810a810700a436d86bf1ebe020c2638a791842099c5ec408380521b6c35f8f5f0072042c36e8349086a372423384bd0bea) (q (ReplayFast.packedGroup 6 0x7162ef87c30ef628020c1c0590232060c2a18eaf0f861dec1e98af700b204640c185431d5e1f0c3bd8bb514521acc125891520da261a0c1c85913420d7425e836507a6168c1c283b3176a3ba436387710ee61de4339853d0a8a32043fb87570ec2177430f838d13c616640c189bd19ce24b407585b714360284434418392b60e14836892d03e6085c0c181c5047e0ecc1828229201a0e4c1a0423f8caa195c241875f0d0608fa1c6cdeb13c50d964d083d314f623da1aec5a30b8e1f0c3bd8bb51341016602c89d684630fa43f741d787d20ca478583c503ee3cbc35e8db9034e06b40c08cd500ca075c0a28e1b06961a9c1d4823100463b720edc18703b50d3e1c0835c853f06241c6405986ca01641a740958f6e1fdc6fa884a80b3217402c829f197a02521b4c0f11fc902564ae8981097e168c04a429f8232279c12585a30a86171442e84bf00b21ef43918368845f27ac55c89cb00b634ac7f84059883632f420d885d0232279c2d185430b8a1edc3fb8df5137e0f9425f83c3045e168c4d1805914822792117c3c31c4637741f281f51bf60ca414f8f9b1e5e3c2c11786bd084e0d343ef8ab90d9a1b3c25184ff08d510ee18687d888671e7c392854309b205341008e69085b121427b434f86ca0d3a04ac5b7012910ae02d8cdc869f0d3c25f885c869f10ac2d185430b821edc3fb8df5137e10ac42e8543085a23e214fc3291e160f041a7865906960ea414f8edc885b168c2e087b90e4a024c7da83fb040205144d1865913c910ae08c89e686cb0d9408c85a3085610b44df89d31bea1acc1bd81890ffa26443828dfb193a2732216c42b023241b448f824b13a510ae74e841a88431acc58c441b8232279c125892e86cb106c1b28e9d0a8616842e287b70fee37d483689aa883704644e98e9d06cb04642d189e70496248412585430b8a1edc3fb8df5122e150c2e287b90e4a092c45983651bfe0c4c6f38912882f19cc6c744118d2615ba204ce9d11610dd6035812c85d3039c1ba424b87be296211ac3db14b106ae35f83e703ea0f1c12583291f4e36a41748d570bde06ac34f8fdd046a005c1a6828b05c9072e1e98a3683870edc2d283d10396171436381c305390e36032838103b50dfe25e82aa8233277c03bc077197a04621bac06b0261046608c88a886b312f412f429982a2051c00c428186120ed452d4269860e0a6208cc92f023216e41638281097e09a4000895d06ea3b2c2d283590e3d0dd613480010232257425f86eb1d961c843928e711c5a23e2140c26910b90466134811905020464134882b0b46171c3de87231d9609a40008904823309a41ba84bd097e0f7c729864502310dd62d28b3f0b8d0da6765890485df1fdc6408eb105de060479e433187ce340a151c42b050312fc415426986d209a4497427381be039400b426986ea01dc2d28269054617142e384bd137e339c0c283d70e861d9c140837f06620e341af86ad04e50a8e13485a5081109a62d2807704d217142e384bd085909ce29e842084d309a41e885a504e601dc3db87c319021dec637821913ee060406682a30d7e36a4371893a85470f9c0fa83c9050a02cc18782a305e109a62d2837508361afc3db8c8104d109ce139836986ea0122139c37500ee0da4139891f0822168c2e285c70a7a12f41b283d3057110463dc872506c90a6e1c4848e84e7169420b83d104e617142e381cb053509ce2d287b70f721f0c64087250ef631bc0c082730822102435f8da8882f169420b841b8502171220bc8e70f721c94738894c86d324bc1ba80770b4a105c2e285c7097a0a041e883690b4a106c217c25f0e6510b629e86bf0841072e1db841b158e39d439981cb145d10860768a22882f105c2d287b70f721f0c64087250ef6339c4d68c6f04e6237a20dcc71076e2b1c0e88e74882f332c3db441187a227dc46a440d876a22aa1bac07707c60c4439f8077081a24bc47c831107c616943758405134637fc3998c8119ce3ac41ba89be881f39c449e440d80ee0c4449788f90b4a0f8c2068c81206e339c1d38de3137d10363998dff1ce2268c3e5895c88131edc1accc8119ce26fa14dc4bd06d101de03b898081e739c404d829a80ef01dc4ef408383e23d4a03bc35900ee020c00088a910ba257455f892f10ba12fc4ae86eb062e1ec476588f9188e1c82041c35900ee22a420185570b461bac26781c904be039c399840911f20f0c2088ddd13ca26fc0798545010510263758e7112ba0f0418987bf137e03cc1c082430e6a16fc62a44039d3a24ba1fec3dd20d10ae615c873287d70f041898e2286b30d644ef43758f7e1afc2a6435986b212fc42e898106b212f403b83dd1d3a22a449781191ca60dd21b4c1191ca600ea1acc98106b20da403b43758a8a27921b4c0010b462174385892f0b6a257404ac5c70f7a1c8c17e809506d10d661f5835906ea01da1f5c55708561edc3fb85a307ba10221acc55707d616942e387b70fee32041ac83fd080621d41eb8409899e0e7a201c5a519ce1514729896287fb155c35f887d0a8a28b44bd43598aae0d621f5c5a50b8e1edc64083db1326085c06681810aae0eae2678ff686eb3a744864369822e03347ea4365920639c44594359899e302a0e1c1c313f501de03b89de8323342c0c842478dda091a1a4c3d30af90d162a787128687) (ReplayFast.packedGroup 6 0x1e9c74c437d85fe0df404c41cb8dda072a0d8c9810362268a196c5650d4e414c70486dd0dae0cb431441b18a5606c4283825d07de2b4c15f83cf10360edc29685dd10061dec17f83f68a5b1ab4359866f109514ae37681b10a0e097415f8303079e23e42958f470d4e3bbc4ef452b860616841e7852b0a7e373c56586ad0d6619bc46f452b91e60edc17387710fee17746fa86ad0cde26e2283c50710b9149e6fa88468a1b14346a38a0c8a1b2d844638e368a132c1428f450786060fbc2dc804909430c6452a43718dda168c18183cf076a09541ab851f0ee212fc29f87f71bea26ba133c0cd14dd06c6454885d07de16e41638371134626040d883cf0606279c2d08543159623e469189e504ce2a0a1b8c37110b90fc62d183250dcd0dc61f785b9002626fc4c082c706060f3463687710fee168c08d86e713ce0c96339871886470f441f842c986420f5482084a081e716ac1ed8283077239c43998c810fee1da4758850b063e0c94191818106e21ab437486770cea0b2407944fd8786419227cccd905c22f12278c197205513b619082431db6063c7f94477883211dc67444eb816e1dfa177c4cb1c3a0bbc09544e58aca07aa23bc4770936182c1a144e381121dfa005c00f001606fa0e7c45d039d01ae038806b002d137e7488a5683f703ac0fd421f80ea39f20a1ce61117a0372071cd930aea15cc110821f0742038c06e8c4f0285136e0378d928313169c0c4448f9ffa0792116c32f02b63852079c283077203cc172850b0cae08b406b80d51415117e34d848e83ff117c0ff44bb87fa1fea25cc4bd025512ae19485bb069a051434984f8875319cc1d441ad81d616dc26581ac843b03ac26585b714be06b66b081931739069e1f480eb0b6e087423a84cb096e06b40d38b9d1412064c52f4499884a1262254d00d0f360a52253c13702a60062252c0cd15891256624846c892301d4795448580fa281a193c3e91ef50bbe07380168597133c098427f899e1d32115ce9f14ae0e8c0ca819b1b26387c70e409987a61f12047c61503d9019e0d28f2a80371f5c177400985fe0edc2d583d307ee0d3c3b887730eee343c6388c810fee1d4404780991d62086471e8eb3026e010c00d86770cea0b2c166870100121c3c1ca835b0d0a1784193822b0706019c13f4483991207b223dc5651ace059c30a81e888d7159431a4467850e005c073843088c701a400b445586524002224c56500ea323a174c4cf05d110fe356818102fd10f603a8f4e886715b4745415982b205a400b4431899e116a210c1811efd0a1e1438e1c883715641d5440f899a10d42ea85ac875f0c9c00443a9819a34c2132c26511310e4e44786b3114d0e361c1885e86cb0df41c1887e86bb1644283434f87a61ccc39284131e650d2673882d50e650cd61e38ecf02ba1fac10742f18d6616a2172c09b1f4239c214dc2fb06ee0c84218427189a203ac097425b88de18ac234425390d6229c128cbaf111d046e2a183d90841004e00989de808b1d0c3988a4a804709c414a4013804601240098023008a1bac7fa40458046004c128811913ce150c2d088f902360112128c4bf049b3a7442e40458dd62b04022411b804623e408c89e70a86168400986eb1d420f0442e84bf0b86024c3de87bb00ca1c8c398811b053e0bdc3df89be80970f0c6fc40458b861ee43928699081d004e08c80230dd616e4163892f13ce150c0c380130786012c25e84bf10ba37746fc81b9137e3d745cd82431301004e497811913ce004c02288f8826b0efc6ee40458ff23c944ae4013804624bc08c89e7030e150c2dc82c70dd63c9c0dc8013008a12fc42e831311f216e416386eb080a0f2c7528741030e150c4df843313ca15841c08ba8808b012c4974013925e061c2a185b9058e012c25e84bf10ba004c12888f880270c4c1e083e301da0a14178824d0a4e19ec33e80af1966094c37f804500260ebc09a83350bce19a2128c9810d16268a04ac321012908fe17c8fd8831306243598c9c84670f140fb83e90652386c802834d1e5e3c2c17286bd0719071612a890c8307225c469814f11dd02561ea834e80b337fc47c402380b207140c18059046608fc2a18eaf04a20a6c04a85431d5e1f0c3bd83d30dc60ca41e381f50a863abc3e1877b14521ab4125881d07d21f7c66a81a7035a096c4168d570d3e0d3470d900500460b9214dc5431d5e1f0c3bd83d30dc6150c75787c30ef60a6c408425180b208fc2a18eaf0f861dec1e9823304a21b8c2a18a290d662512128c059047e150c75787c30ef60f4c3718233047e092c8368904847f08cc0c18059023208fc12883490ef21e546fd835c86930d244ac425186ca09441a4c3b50ed60d22128c94304a222fa11fc18300b2046411f83930ef21e547578d231d350e4e1e986e312b508fe11f83658ee61c9447a8e7112b108fe1c4823e8467016408c823313ce150c51486b3137d0d765578eae846716e402c83ef0de2060c08c823313ce150c75787c30ef6096c5368a6b0eda20fa119c183065201641e2811913ce150c1258a291d5e1ab43e1877b06ba02cc7858f7907260d941194393878a04844978edd071b25cc3ef435d8a863abc3e1877b06ba0d9617b8ed486bb150c75787c30ef60f4c67186730496096c1c4848f119a27d445a423f891e23da0c1c0590306))) (q (ReplayFast.packedGroup 6 0x16e437986f100023bca0e4c5b30ab622f47d38435099e072403a82391f5e039c7a4807d172a387c6e48d891da508e621a84cf039201d423480e701c237240ac83508467132c11941e19f4e07843798239178a161c35d8a42808313742d98435099e01d4234841f008211f4157c0e1096508ce21a807514de11a407380e1046508e626586f303c2329c11c423d80ea08f214ac32920a5097619483c702ca38dc30a848e84370f442d287b70f723204392821a8467107400b421b98de086410d8c70843b2c7c236421b894e343a107c145153907ee2ad8488831701d40c58a6f0ab205a407084828317156431a401d8b4a320452e8c6f0432428c319818b003907de1ac8770803b007400c41d7907212820cac4a51ced06261de8f44801b00344c041438f52394209ec4bf1329030e18b80c2801b00344d1410d8b6e0f0c3be813d1fa9038e12b8b991615030e1f2873e81071ee484740278a7a0d0a006c0c30106003474e85b90de2050c2d1858101c607dc2dc82e101d616dc74f8a570a0e0cd41d08397074a06540248027097a0a4480780c908fa12dc29484e91e3d009e4e9802710021e542e0853f1399009e6fa89aa801b020c01383e51c860624300800d001e05a479486cf0a09009e04180c30092009c00089e7089a21441ee89ab0d66373c670853f02be1c544e64027809220e4013885107ba168c4a582831ca2396c72c810d0e6614f425e89ab0fee37d40b9c39f13cd009e013817311f106261f2831718f905ce1f28e43192a2d840b28e3704ba15cc2868fd4804f239c12e81651c6e400433180271e9d04361ee83291cc619bc70380cd0d5a09043728c8b059d020e0618083021a3a740b98acf072605ce009823b11cd043604180c3021a1bac56080c301060124086c10d1136043447380130b36395c2dc86f10312279c000861902e60c6441c8a8d139a151463283dd03ee338c33984751a5e148a0c4c5431cae046c1ee8dcf19c626fc35686730fbe0da40eb410d877e07ec432810d03120f9439f83bf0b6e3f541108f9d01e23c7486690db0b763d6a0fdc3e50026163447c41d788ea16dc7fc418987ca1632086c1190b3636b4270820e8107020c3758ac10091020e04180c3021a004c74e889a821b020c06183dd1d3a06242dc84cb021a19cc671853d03f6224a0c4c3dd0b46165c26581ad021a087466c8673011242a47f6408384360cb442e83dd0dd601241f283bf08ea100417b8083057e279c4ae8e510e661d6c1d4408380920efc37583e508020bdc45483dd03120ef41418e510122020c39c8737063e1d643d08295044e0d341a586930d4e05142b789e4831322a42a18049077e1bac1f284010b4625740eb872d0e5e1cc43d2879f0f76170c25e82af13ca062411942af9de20abc67441d783ae0a7e14f89be8437086c196c0131151086e10d8345065a168c4f3837d1b9e171435987b911521e7c119c9e512ba26fc0a6841104650cb61a289e7065a373c359895d137e1a9c119437d8a8614fc45043458b460cb472d885c865b279c179c5431151086e000885d12ba0f7472887330fee0fc20d8c4c7068a2aaa061c0c30362257a086c0eb021906c60d8821b01861bb419688d7033703ac2db8e9f14ae0e5c0ca819b0fd60bcc0d98c30865b404483983b7133e0df44c242919d3e0e8c52b8ea31c3a136a10dc0c30522086c06181b103c6235a10dc0c304360a46009888884371bb406181b10b0a0f3c07585b709963584339821b076e153467188830a7e221210dc5b701d6132c5ce8d610c620edc0fb84f90a75030e10d81b101860cb427d897f0892160461c829112d113ee009887c865b050c08c40c383620cd406142e1954a069e1e2832c8187086c0d885850186162c1f780eb0b6e132c6b0867300924232061c6a70b2e0fbc0fb85b901d616dc23a84cb035a2e7417081a71ac23f4c31886c101861bc427d86d68b17162c2a1854512ed162e43b853f10f116160d880eb14dd16061f483291ef515fe17d88c08afb0bec4ae4533876a0bec7ec42cd937e37d447a421b8dda0b340d8821b0a0f0f1474f822b0742429a10dc2cd0362141c10d823b00260e4a10dc3cf10ca004c2d181f701d616dc2658d61173a19cc3188a8509f2200410d88f28a0f06c41db85070232004c453906d06fa223a283c3cf076e03ac2db84cb1ac219cc2a688a8866b03ac52b819503360cd21c9c865036a37ec45188a720da295c44783930302141a166c6ed0599050e2ad8142859b06c4166853301c7325471b80ad0142038a299c1b10a660b320a1c14302d2050c0cf806f03cd14ce83990110a662c144ad854f86fa2512299cb05079e0bec12a87710ef21fdc3ca80eb0b6e295c0cd8a8515323abc33984bd0a7a12dc23e81591b2601bc0f74335941210c2166c1b107de16e42a781b5078e37ec74b85330ce603ac8368a570de22dc41668bd91976016c7c883348a67004c1e7853310de21b429f8ce28a9f06c42a7857f01d616dc265857d1ac115fe00988648afb230c3398533879e14cc12a454f960a14ec58283cf07de004c13283f70ee61c948608d0e8a7716dc07583cf07de11d426584b70ce614ec132854d8b46338c7748a8503a231d229dc3f70a671dc43fb8a84875329bc1d487188a632b2c28f83b5102114b64aa81cb11e114ae35985079bea) (q (ReplayFast.packedGroup 6 0x6fc2b6863c807f011c2ad88bd029205941e3803f063a03bc05dce570b363fc410883a1074e02a405d89b31f8207aa01fc0470ab605240d588bd02ca0f1c65e8c95219a2d841f1863d0aea15cc6eb90031f9a060401f83a71a8e293417a40ef81de214210dc3b50b4a1714648821b14061eda10dc3b50b4a171404289be803b040c1e8801c829332f40a4890502920944461883512ae389c4a688350b4a0b0c10d80ed1d5e171c847853d097a115c4ad4149829208bc1288cbd1056389c4908265860a168c1e98264851716942e287b703e60a7473b876900860eba0a4c8f9045e09444f285a50b8a1ee43929091029242b404b87b719020b0c0e1422f845e09444f2853d0a7e21744f380ed099e115a128c25112b909f629f895684a3094447c425393ce14fc4794251845e094472887250f721ccc640825313ce3b6c84787c7136d094e11785a51cb212f42178e5084a3394439987250b4a39643dc810304a20dfc4f3425199023b6c84789fd134d08be65e892e83c31afc52941c39d62006428540f9902e0f44371407380e6289427380f914de031a0dccc83154d06260c781a8830b0c1c3ce40cb9bea26e205bd08f09b213d2023c027115100960238027004a0cdc0e4903b159d011e0128337039216e43e580471eaa1bc45354047804e00940008184804f009c02480270dd6009419b8df70391009e012833703921f2c2dc86f11e6216e419b81c9004a1f2c378837d008e009c287818703722e92013c047004a004c15f80b70312032c6fd86a7004e0782065c189004a004c19b81c9061e011c06581c3007607860e1841c8313009419b81c9002602dc02387cb03121a9c013827c8313009419b81c9008e1f2c214801304fa1514192418586fa094a065c28b0eca02d478e80e506e9009619680cb0092032c01286eb078e0cdc71981c8819722a406589e70496011a065c025008e169419b81c9035626fc1eb8185151642ec24e87470a7a0b02012c337039200943758049077e38ca012c8a9004a011c47c81c313ad011e1be892e804b0df4012804710d60cdc0e4837d077e229c432887304a20ca43e38393045e1c944069091080205145d14025808e00941ef8a5913cd011e1df833703920f8c17183fe804b0df40128047120a168c49688b5147a07843dc86590e4a0622023c025066e072402386bf06520efc35288950196154466b402586fa0094169892c804b011c226859708460092226c5a306fa07860f087250f722a0c49540479f4e0cdc02381c8885316e444990bb049626a2192c9a7030a0c9463f440187ce0efc188840086eb134c1ba428b8516037c23c80a5010d107685d88de845f0ca41df822e883703b4537441388ea1c5a208c1b113cd10362068a6e85c729bc1718718881b16cc23a85468287050c2e1440b86520cc4090834c87e338643dc427b84ee09ec5f843a99aae1a7a1d2c5b710250e4e3928e5110e50df619b8cbd03910a7e2f385e30d81072645481c9077e0df43758ddd001a07244c0805706fa143c0dc80130dd6150c2d0892f07b6061c75287430e0a0a7c71488f9141e12f41c986a71b660e941d485610dad0ea628786ad0a4210a47a884b4874b165c23a80e701c2282424c80168727061c2a18a0f097a3a943a187050e821e7c39280130dd6279426c8a270a3a3ef40a682010d5a10a434984f701121b54205863f148e0e7424d429f925e0f6c75287430e62150c14f885c86fb015c4c0823506950b965d789b885a7046c48c41e1916a24ac44689048393015c4c0800d1152012411a892e80ef0a740c789be80af279c0f0805708fe01dc4c0834b03921bac169837d03f623e4085895d080e0bdc14183bd05ca089c1c7c07515c50df642e8abf12b90b4e1c78000839326041a581e100ae11fc03b83bf05a600041898c7d0742414c0e442d388fe01dc16981fb11f225741418e71077a1ccc392835b0f8e26fa169c11110b9062e4ef8b6111f1015e02b834b1302062c4ef80010b4a2d8442e8d7d12ba1d043928e5111f1062e0c589de835f01d40f64195832a338a02bc1e106960b4c08c898106fa13742cb8fa70aa21eac02b81af081617bc370851486fb279408c8e2906fa0f6c45486eb0b4a23e41d287410e4a0e4a1d2c21719ce06043c189be872722344ae838f8626101a1bec1190f5e0b3c08c907b019a2ab4339861c85a72604000811907b6169442e8d7d01a625743a2828305fa1d7419282d2858312f4160436980de118a1acca1d03d90d2e006892e868b14f42f9434394ca23da151c7790f2a0a8a18cc3db0b4a171429884130f6d0be61ed89ee85c30a0c17c8e2e84cb147c565840c83c301244f38981001a275c0f0892f05c20c6415f82ff04c90c66006898103c2275c170892f0b4a2c14531885d0afa09962d28119079e09943b88c81043231bc066818108350b86497811903f62174119c2250e150786006898113ae24bc0f08233057e062c3d784cb046602dc1e782e104ca0bdc09780cd059e0e3a170c5a504cf1dc4640823984ce0862119c239117a156c17082331d050b8658284750b4a0f3c13290cb0ee212f464087f7043203347f38ecc847306c417082390afd0b862d283cf059e1422132c3cf07ee0edc47c4239838609920f0c98113ae07840008e8304710b3e4f28545115108e60008319149e) (ReplayFast.packedGroup 6 0x32f4646800d103207c4419883d02da212204cc0991fa226fa04cccbd06aa003c01c80150186180404c83170fb6430c36680e2818716e40eb40bb8bee056c0f4409982d6109477640398072003c2b289bf00df03a406e40398176030c04c80fb00720ddc037895a81f7003c3519073117d030e05d85a300720f640078565018607c465e80fb07fa1fec37286ad1a76279a07dd07312fd030e05d800f0d4641cc47b40bb801e1a8c05d82c3001a37d4401877b018606ec74e894c8187003c35180bb07aa0b0c00683211bea1fec82081f1077206f474e88e4817732f449b8cbd119a37d4401877b007206ec1dc8cbd0ff61c940078565066a3a744b5809b00ea07fa04fce71132902664ad8ebd1299003e65e80bb013e030c0bd809f0132003c4f3409981fa03ec65e897b001a00547e8819b128e250469c83030131066e1b889ce82f703f405d885681fb02ec07d8cbd01fa279c04f800f9cc2067c2ad8abb001e058c344826a81fb3f4407e82250a7e168c2e087b70fee37d44df40fd9fa203f441f8835109614ac6fa81810ffe33e43ae80cd05c103ee3e6809e8177066c04fc0fb02f6079475e8cbd013e168c296894712da394472c8e5b07ba1ccc25e87f70a7a0e7a04fc17b197a00341dd81e51d7a07c407d80bb107620c442683dd04aa0a0c14d8773072a211c18f83e9013d07960bd80fb03ca279c7e889571ca21ccc3fb80ca83cb32f4006817b03e203ec05d883b10b207ec418417b91e203ee07d85a30072406c39987250fee1ee484785c50b8e14f425e8cbd13ce3af40cf8435073e14dc35f896081f73f4407d817b1d7a239a0bdc5a303ca171411387b681f716dc64685a3197a00341e983b307de02ec40c88b707ee1dc43fb817b13ce03ec37c853d097a0e7a0bdc5a10a7e03ee1d983ef0a3e1b1c45b8377102903761f4817a817741b407d8cbd01ba3a7483980ba80df168c72f83cb0742067c7308633055a051429e8e4500de079a05dc1f1001a0cd405d89b512a625dc14d89c8817707c405d81af1282258c53289ae835f37d463d81ba81f732f400680dd20da236c07d907311dd03ee6fa88030ef606ec12840dd997a0034117901b0e661c943fb87730f720cd407d908f001a037412e8c8d033a167c2e2853d035d03760cf8e610b46389475786ad0a7a14d40f6806f80de037212ec1bb12ca09544a1422f9d3a32f419a907320da08bc47188c9117e0d0c47440bb997a41b44b689a701763e12128ce9d11c106f617d809986ee026207dce9d002a094407d8cbd1d3e41cc83683cb138625244b781bd135103ee00680fb131909460f885a10a7e136401c815520da295c0c0852b134a24fc6f987330e6e1c942b887a10f7212042e0422f8072168429f8a57030208bc3aa87b70b8212f414880890a5622ec46288d9045214ca117c50f044f1fdc16641fb9fa2211c25d8526816302c446f41e58a7e279a0bdc19d03da3dec037832f0b9905b61fe8f848177251c1fe89a681630c841bc8d16812f02c42698071025501de00590a5198a032201fc3291a5a355c34f8f13081500e665e800c8037063c295401580360cdc00a834a8037025c03b8337008e00fc00a8057130200e400d83450175006e0b68d231dd6089c04481fb003502ee29f850f10ae3b9c640877104aa30ca01cc09700ee0cdc023803f002a260402b85a10a1e42842e287c30ef60954428825d0071025e04b8337002a015c29f827d008d025e023803f02ca0f1c00a898107b6428414e8181106a38dc24780a1015a03bc1958462807f02ec19b80151302015c03b803f06aa08bc04b853f02f6011c55288f282f70cdc00a80570a7a26041ed80470b4205ec17d8255153a1dc40a28c81042e060422c417b866e005402b80470a1e2a9461940978b4217143e1877b04aa239c2d085c50f721c9414190a902f6025c06ac3db053a063473b80d503ca373a117c07701760cdc00a8981008e015c1178aa50a7e0f6c42b8ee703720bf4640904d11c108be850831910a100fe19b80151302015c05d8077008e2a9401f83db0b420a742e2818f0f861dec12a89ac80ef0cdc00a805700ee08bc29f8047077e0ca482989e4845f0f84194833700ae168412885c480ef0cdc00a805700ee14fc0238aa505c901de19b801500ae26041ed807681770cdc00a804700ae08bc05d427d954a255a05dc0bb04fa00544c083db129a2c144f7427d86520cdc023801500ae0efc829827d211e255a13ec3e1065209466f187b681770cdc00a898100ae011c05d822f954a09f205dc3db017507ee12a85d70a650796357828a837327447734015808e2a9400a41ab923237d44964149a11e24a200accbd002a24ba077c1ef03ca14f4841403993aa006e5d789ac802b011c0a48015003600e407789e7068a06aa077c047029200e400d801513ce03bc0d5853f137e06e442a41ab87a201da077c149008e005401c801b13ce09f41e880bb853a063c4a2403f8a7e0b9201cc165078e07d419483e70752386a00dc01507de16e4023814902ca1bc42ad8fa703f606ac45e85a5078e0c7400d87b70b8e02ec25e85e5086a0a345ca8038802b011c0a48165078e005471b80a1015a3fec78680691e9d00560238149197a00fc4f38015063a03bc3db8c811db60b544d640efa11e273200ac165219a2d84801801508aa)))) (q (q (ReplayFast.packedGroup 6 0x3a6074800f000e008c2d189e701f603f41e88aa70ee2320410c80cd18de06043bc87950fee059c06b8e3d0b9219cc25e84e50a0212d42238e4e81fb0f4c4ff87790f2a12c2074c85d01f6279c074800708f600544d182f1137d03a6003800f002a03a207dc0fb13ce0f441da89e50a7e27bc10d898081f7003c00a80fb029224b2074c47b035603a440140fb8f8603a63bd83b5122a0f4c18290c6818708a448a40938c8e19e437e87e28047008c4eb404399021fdc021402392ba008c4f380e30b4a0f440498267154d008e07185a501262a9c3b883b514c6320476d8023130217644df40198032212a049c02310b901e61e986c680831af400b4023800e3a5c1cd863902ae412405a8e1d144a0bba003c9d70082030c01185a5000e03341e8821919021dc45f1810301d200541c1882e8083008c06185a5000e03341e8821919021dc41db830507ed008e00780e90186001c06680150046010447f88fb103a024c54d84bf0e721c8c47e81168083003c06180e90046001c00a80790e4a1dcc066804080f339444134041940a20844888309097e1e72011c00f120a03a4061800f002a008c3b987790e4a1e546388d0f1ca201e40a280891052168c2e280410b8d008e00780e90186001c0668015140a0edc41080911ca227fc1848a19022a1ce41c88759004503a6061800701d2169406683d104320edc07683d119021dc41fb82ff130103a60b5800f018603a400380ed121a299449340f9832e08b2074c0c3000e003c48180dd01da003c0e287730e4a343c80d80890efe24aa061c007019a005406180e90b4a0f4410c8c810ee203e440888b9076618da07ccaa701f1030e00380e90b4a03341e8821919021dc407688c304aa2332052c5a5097e030a046c7fb0e821ee404685c4808702344f3400793ae003c00a8043014a040c00381cb11fe0fec47d400780860294081800f000e072c47e83d30206005447d83b7153a0fdc0aa877301f62402052c00710b9010e46180a501d22a9c3b88c8118de1fdc18483b507a21694865851f097a14f402185dc814b001c40d40438a2e05ca003c00713ad00760d081ea800f257400380fd01c6007447c80150a7a029402189751ce21ccc64087f70f0a31bc2ee851712f9010e53280431329029629e84cb00ea10643bf841308d202940c98501026d010625e853d203d007607180fd000e062447c801d002a24ec1db83d10b4a14f403a838303522a1c0c082f7041e07aa00ec1530a7a05ec161801d137e01041e8819b13b905ee00a8041133d054e00a817b02a505b61db816c833741bc17b834882a70f444ca815320dd062647c80e301fa001c04f83d10a7a134c23b80890706428a0bdc3b70b4a0e0c0b6c1a90a2e117a0b5c00f120903ee39280fa81fb03f407141378cd610e466040fd8b4a17140cd801502f624ea07dc4e31a1d001e00389d681af32043fb808d89e63ac2021c043076e0f442d2825505f60d3c3b88a9d040a32043fb8151028e023463782190dca145c06b8a511ae9010e0f9829b003b06ec00e877080330ddc0c4400781c60064021809f000e255480d87330e4a32043dc8c6f211e06041d58958800f006407180070086027c1e880fb03fa276207dc3d10086027c0aa83051539027e00a89a2808723040b5819b0b4a04dc2e384bd11e214fc22b88f4800f038c00c80fb033e001c4ab83b720361c943b980fc800f070407180fb003205b40cf8007076e0f442d281f301fe132c021809f12f1010e1db83d10b4a0b0c50287710ee632043928c6f0432080c14c8204800f11fc1e885a501fe406c0aa853f0e661c9454e8c810ee61ee417d8c6f043206ec2e3804309861e5c38d8729000d067e00a899b02da14fc00a8a6f133d05ee1e880150f861dec0a98f8c82db0edc1e885a5053a17140c087b90e4a36341014153860a24ea07dc0e311e603ec29f8a6f11ed04de3e1877b140903ee0cd816a81c7003c497409f84aa0bec14187710ee62a743b487f70eae0cec3738417095102161d9901b0e4a1dcc1e9838307e9006600780150a7a006404280fb01c616942e287b90e4a027a071c53d121e038c39287b90ab63aa448e40fb810a239a04fc09f128e406c49c409f9ce242444e081551311021600c8085013e0f442d2853d02f5027e29e85a5002a05ac04f80151279027e2e287b90e4a027a042c019001e021429e800f01d203ec2d189230b8a1f0c39e8e71120103ee29e89f3203503760078085802a245200cc53d001e02142d185c50f6e1ee4392801911ce035680d89ce80331fdc64080ff002a243c4c588d1127238f42858eb1212242b41de8673026e054c00c8aad050626341ad80d4810b14f406e84bd010a066c00780e91d5e1ee4392901b125503a600788b2810b14f400780e90b4a0f44042816d159502161e885a5002a22e42e283b5010a27bc3db80fb1921066e1e885a502f70ecc1c186c682db171417b87b90e4a1e44687416b802a235207ec3831ce903ee4c082f705aa233a074c01504ca23ea071c8af2036246a06ec4cb0b721bc46094039811228fa00bd06707ce13c400b400f8072003c4f3819f1555030e1d685c681330c2c127405390a206bc4254039801e00e4106839702ce3d342b18052807300e42db8099197a323400688f903e20fec4a7897502da26c201cc5b70072) (q (ReplayFast.packedGroup 6 0x12c86180e881bb012c42e86eb01d237dc4ae8e510e66320449785a501ba26fc76d83d70472279a06ec04b10ba1bac0748df712ba39443998c81125e0cdc06e89e50ada131c41189e7012a14fc28580cd021238c4114800316050376025885d0dd637dc4ae8e510e721d6404880dd082503a649785a5009621744c08d7d0e821c9454d8a3f2036277c044877f13c90046077815705da03a4008864881df287c7a683a10792082421b83f881d316dc0b1815705da34bc0d940e384522b8206ec65304d102562d0809481b334d46f2821081a307742df8e66816f1c9451f40a98d7a1b6a050c59920c5025629f814280bf12fc492404b80921bac203804900be012c18880b680bf0cdc02480a91c5223e406888a9070e37fc0a5873319021d8c04a89bf009202841f086bf015238a437584071bba2e1c188839902f2017c1b7409581420124545892f092e0f942da89811ece0252068c04901420cdc37584070ab60c4c188803502160e3a054c0a100921bac08c89df080e156c1898311006a17940858ae301b204a409281ce8143279c025c6eb0096012418884068097028401789a3009623e405088a913020124345840281431bac024804b01ba0fac6ee83e1026a0e641d88327130223e449789a303e20f6c4ae8283045203cc4ef84cb1c622ecc5dc85bf014215944f2901b01a202a439940dd809203744c0800d0dd6101c189892f13462a944f289bf0a7e0f6c0c786b302fd037606e8981125e032c4df40dd8fb626046ea89be81a314fc32d40cb86f20f6c276409f918608a446b404b8b72012c71482c680970cb402586eb009226041e18e2b1bba027c1d083e5200224bc0f989bf13462574359818f06f20b22061c1971b41012e375804b0091029680d8a3f09c6228a04dc0091151025e1968009800e002418980858ada09fc00f821e8013275c04b8009000e0c3c076809b00ea133c09680891a1e1ccc3fb8ccb1fce38fa004c0970012026c2b68075014a279429f8085016f006c4d14009800e13ac00440a587a20edc052400993be025c07f809b03e207040048980812f24bc04b800681530ce43b440a58056108414e40a3845602bc148409f862632e41d18ac2813723e400380b3079208240ab8a1f08ce001a04bc0eb045602bc218408f87a207f203dc121054d015e26890ae804f0704013402f866e072200dc33700ad004e0518286801f07040094007805e006c003800f1d7e01ec04780151186241441a80a51279023e01789510036104407185a5011e006c01780150efe022449e8a3f0e661c9406b8cf48087138c51f402f81c6023c00d802f0b4a21747288e5b0e66394c021402f81c6023c00d856300ea0f7c017408f8036001c75f88f880f7001c00d80150aca00d403a8e6f08d607b40ad807b15c610ac69b407b862209cc165401b80362572011c3bb00f5006e4f28007011e15b4071801b013e217401189e7161a2a5404b87b70bbe277a011c3df0b4a07cc29f84d90046428473b8b1919c60a7430180cf01a2187c3578647031a09640494097a09232bc0548b08811f038c047809b077223e4728809700f5028601a8bba8137169400a88d71ca2396c04bc7330a7e2a544f3408f802a006c07188430772206c03d901b0a7e1ccc54a885880f7055401540359bca2e640f7401f80ea0d6431a401b93ca007c003843d02c6055c00d853d00ea0f0c71c80150a7e279c5848067014232b42ba857300f613f4571402f8b4a03bc0f68145030242e4848401f806a038c01788f3087a12440a281812122007c399403581c600bc04f8491030223e41ef85a52172406a017c035013e0ee400d800f002a14f412980750b4a02dc21e81ed028a06040cb817d005e080c399872519021ee410a85c7019a12e201ac01b001e2d8a015c5a507e2171200dc01b005601d4033402b813e006c2ad8007002a00ac188810b0452315c6f08bba8057027c00d855b002a08a401582371775006e00380970e92038c2d281f3013e0ee401a847f0bca00544f389e51302006c26c89bf0fb213f417b82290136170403a856d011e312c2468b4e81370a0c3db87b90ae21d5c14b8487047d025e01a800f125e23e42d2809b14fd00d601a80071c52277a01ac007002a025c04f80c30b4a00d42e287b90e4a406c4f2403591da10f42b6807509a607b40cb8a1102fa08f401b8035062211a427f813e8187169406185c50f6e1ee43fb87252036032c4f140c391ee237c00d88f2812f030c0078015087a15b403a81ed032e05f421e8035006e01d42b6892709a6025c2348a49027d030e0078015016f10f42b6807520e207b409c81be8047423c3dc879f09b2005405b84f7067a0cfc09d400793ae257406183d10b4a03a42ad80070ee21de4640879518de08642e38181019a2b22003ca050186001c01180150502210a061c0070046003c06e82a31409001e0748015000e03f44d1400781d2003c00a8915000e156c1c18075099e10d424a8ec8800f005400780e9000e24540c081a50332068c3f5855b12320ddc19083cd076a030c18283f30ee21dcc3b1876106be0d04356814520aa082a03cc5a300f1008e07d800f004603a449385a510a60d5c0fb8aa681f7008c074800f124e03ec07ec55b0b4a133c22b825f086a03b43b88a2104aa06ec4b340fb802a265a00cc0191085) (ReplayFast.packedGroup 6 0x328c00c88431eaa212a00cc001001a001c002801110a20ecc2d08337004a006400ec001000e0f2405080a70aca059c2cc80f9138a01b400e402580220ecc00088570a7e008e1c18078803706c445340118002001c00482be801b2604008800f001a06c400d854313cd006e00080251d59003600d8011001e008c086800d004a00042d185c50a8614f454181c107ba171c01d89e1097a0ae46ff4025803600440078023021a00343dc872500b1008e00d8011001e00340008023004a06c44f38acd11f101263dc87c30e4a1dec6ff8bb511c9008e00d80250022003c00080230362279c006837b137e275c1f48231070a0122012c0010022168c012804b95062792017c14f03b9009600d800d00221f0c3bd8bb513ad008e008800f0b46006c00680010046043474e802510b206c440c8dff0e4a1ee45e0402580022b3440c40238022003c1ee85a3003600340008023159a37fc53d87250f722a0c4e981b11399008e011801b0022003c1ee85a3001a000440c8787035a19cc542880110061e543bd8a83176a104c47040238036004400781e310b90046454802300361804737801b00460f942db8221030200040038fd1005e03fc15f8011001a0004058802513c9010e0398864805f008c126801a804700bc0118043009a000400d800d00961dcc3928011014a2192026c00100360034017804300961de43ca85df0046227a021c89b004700bc00880ff0002001c15f801b001a008c4eb804b0ee61de43928795211e006c00689e500860182011c0ff0002001c15f83dd0b46006c006809107660c0c02587710ee61de43fb87250f2a1b9c37285df0cea008c28f85170a2614444768a9d147e39a40a881470116041408784730df6091402640918002006c00688e707f6271a017c011005e000404d880c80e7406c451402f8002002400382bf0036003401780531cc6067407c80f701e2330451284e4805f00040048007057e206c42b802580020092008c01b002222a2012c0252035008e00083cf06c1006e4978981003602440498023012a01cc0008009005e025c26580b51bfe394c4d040b580021c9415589e6812b01cc00080091ca6229a039c001001200bc04b823500e61c94021888880470004004802f012e008c26580b5012a0aac3928dff134502d600088a71146222481982aa812b060c4cf800107762a8c01540238002002411a88870046228a049c8f90123006c048801b0002000c004802f0126025405480b5134600041ed85a5012e0ecc1c28ee9094a41f205ac99f0b4a00041c282b715062782054c0010135025600189d68127000400480930496000400480950766222204ac001114214fc17c40938002092c44c40918002025c05a877e811b05b45f740738b4a0004046401b803624ba025c3b305cd006e000804b008e260400d885d1472044464087b7211e2ebc0488715000228e464087b700e502460008015078a26c414a89d88097012c4c0408387be16940f980010a7e136458c8e7719c6180c35880cf0125018603088f88097217451c800101a638043a0804b21421c2c041809105e61042048c5a503e600040038061057e14443868471134612f439288f9007233a2041c0010e1612f4850853d14721d1c4008c810f6e0f6c2d2808301220254541839f13c10256000839f11490246000908f0a862282041c001000e0afc039d08f13c901860008aa9000d012e42e8981000208ca011c0010a7e008a024c001001e150c4ae830907161dd4398804880330064415404983b215840b8401180020044003403f800231e400340258e4a020a001c0011c52025a000c04900061bac0008ac1125d0006001803f0096217401286eb0002069c3e58981057e279429f8061097e277c30b856d097a28e43a2875d01a60efc180809100e61efa048c04b10ba26040698213137e3d740c78243174e201c5ba407387b61f2c05f824109fe0b443398ab5096a357c054403f8096000c42e80250b4a0efc375895d01960f8c2028e2b11f239443998c810ada00fc4f388bd03c226fc1eb8219042e03340c082e3086a01cc51981eb018e2c5c2c3858902d2139c16f82d9208e41d201fc04b0006217401286eb12ba032c55289e507c638ac47c8e510ada1ccc6408091077a0efc29f84d9012a3b6c25e84bf137e277c01f84ab142e3a2406040cb8096000c42e8025003626040dc8abf0315000e00189a2817f0f841b6843f19a900d62a181da8007012406583c30096217401a88a9001e0cdc3758065000624bc3d88c79062e03d483280e312b9000e01a88a9070e032c025800f0dd61694001895d057e02fc2a18187028a37dc33683db1301000e01a88a900962174032800f0196166c1e18337051e08a406c80d1097a11d45098ae1170229bc00140d1866e032c1e180351152003c2cd828f01b208a42638bb8819700d445488f9019624bc1f28dff0e6e1cc40a5804b10ba01941c381dd03aa16fc2a1818113ce0afc7eb895d019a0612065c035115223e46ff87370e621ce439187331902052c025885d0dd628e44c08df712ba0244068403580961bac01a83c31c56101c7fa8ddd07c624bc4df898101ba257406582be81bb0a3c18b403581d232f4025885d0dd603a46fb895d045223e40488337125e03742d289df018e12fc59c81430a7a00d2074c6eb11f2))) (q (q (ReplayFast.packedGroup 6 0xaf2011c30505fe008a02fc31500360c6a00fc56d14fa18fc32084d70ba61b24366807503da10f409c801f0036179418a8cbd09ae00f403a8ced008a0a3453a8691037d00de26b856d00ea07b421e846d1ffe372401b807d084e1b64297829f06d609d202cca1d02ed0156185844a80a741b426f8056809b0c6c277831c80970e044c1401d87120e1c00e40478f3e05342a084d9085a1c3200fc4d70ad2011c03a801f0261012600d81c6808f01d426b8132807f061c63f403d8aea31ca012c3651116220200dc0030ace0c4c4eb801b000604a4708802505ee174c37588a90b5e0b7447c838907161dcc3928fc913c9006e01284cf0036000c70885af05ba00be454817902ed006e2678025078a00bc70885af216a172c2e9855d0aea15ec454803d065241b40bb9007003634ac01f834d1b9201ec23784430d920dca01fc6cd090900f601790b50af6133c009830f06263d7401f812b01d6039c1f68ae3007a01ea01fc02f216a15ec2bc84cf078a004c1878313015e0a84154811f0ede10e470f907507da3d6467c402f878a133c012830f062600fc05982a9005e3d74571402f865216ec1a6802f0d4e401a01fc4cf0256010c37882c700a9009603a80410006009402083130006384403a803f008b42d42ba84d7095a174a012c5cb0049010e27f90b308d901062b58002807f00344eb403b8aee367201cc08706d100d62d88a80805f2b8c66e8d3680572fcc57981cd1719009e51d8002804b004c22484cf087a15b40ac816908720874219400180021312011c00112650076000898e803728cc69f86bf04c500661c483811089005e1db8d831f9100562ca8ece801b000c00688f913ce0ed42b580151c161bac49789a300de37c44df81bd130100562b589a3002a1bac2e984d5011e277a006c9e711f2005c2b58e21076e00346f8856b00de153c49a401791f215ac71089a3125e00562b583830b4e0232008c5930a91003e2af854a801b13440514009813a000a003cd9704420e5c78340058002216a001c9e90003003465e892f0002000c023800500222ebc4df4005801a00040018015050a1f2c1e285b90de229ac53683308007268c00180050012150c00380010822025a004c001012e002400380190035001e00080970012003420d8e9a80070014001800705e6279c454854503622792003c003000e0004007889f07f62032003c00f0055000e0008007005e0014001801d002e004429f80010a7a00344eb81af020624bc4f28027137d005e008853f0002001c0068023061a0f047b6853f0002215c41580d7002e1dfa011c001000e0044006885700a6104c3bf86670cca02f40558040803b000c000885d07f6277a001c00311f1006600085430135005e3998038800b000400285a3004a005c00e8001000a000c00680190152008c08d8035092e22d201ac0030811008e0018e9d1159005e00e800501fe008c01a8001000642ec125801711b900d607f802300020024015c00310c9008e2d2800d058600041dd802b0b8a05440a387b70f72008c05b401d800200142d1801d004b171400087b90e4a37fc04d40239902070a00ec0050032007474e800311690076006800500320c442d1800105aa1edc2e240198b46000400280090032008c2e2401787be00040ca8096800b009400280170002168c2e287b90e4a37fc006880d1cb6328c4394017802e0094002800310ca003c017809f093e0072017cca3001900160028025804a00bc01a85a3000217143dc87251bfe226a017c025003200ba012c001002e1594012403587060b6a017c00311cd009e0ce8a2b017500962dc84c08047000c0248860802f000c00085a30b8a1ee439280171bfe010c00080170776001401180010b4617143dc872501aa005e00188f3002e000c00085a30b8a1eec39887b90e4a010c017881a802f000400b8001000e000c0068ca311cd00661d98003000201e41c2838c802f0ecc01140058002009400640038006001401389a2800700040018005070a0fbc2dc8f6880070064002800f0002000c4df811b0821000e00c800313ae0014007800d002e24bc1c380650362279c3fc8cbf006900761c38bb2803300140e082cf001a32f44978003000a00644f385a3000a000400e87b7009500760008a9480331fe40c380448007003465e8005001e11d44eb80030b36003400084c7142600644f3840d0aae10d42c385fd105500664eb80050002092c001882a802f0f0c3f340059152006400b803f003a00340008007000a004401d805f07a6000467086b3123100ee026800d0002001c0028285079224540fa803a809b00740068001000e001402f8098807705942dd8121066100760068001000e001401d8920802f00fc00c801100022ebc4df80170002001c0fa800d003a01347aa813c809b00341f3801103e616840008007050a1f3c12390810b8e19cc35680cd0f6e0bd464082491d62060428c857109e211c4518804d0321007600b800d07ce00040088007050a0b0c00e8059097e020c4ec4059801a00043e79081049e19cc06689f8802f00440008baf137e00441ef80010b42003400383e70876057c2e38ce10f6e1ab46408eb1030228c42788017009b15b4512816303d500ee00080259946001a00cc001013620340068001000e0014415801100022ebc00681f5000e) (ReplayFast.packedGroup 6 0xfc023804f003222a4045800b000243845ee404f8116002c5ef4047803222a40458047058a2d9402790e116d1013e045800b0001011e5ea8bcf21c22f3201fc00b16be2e0c1628b848077022c005813100b204ca01bc08b001a00ea013c00b011604c43f2804e803b022c0058bdf17ba122c59d4017981a2fec2458b46802b00a4375804a8007022c00680030dd6009a001c0170006005400e80191152003403d808b0ce624bc4eb88f9006a0f4c5828389007a2a242298d3f13c500760068036802b000c00c88a9001a01ec339809113ae2c142d583891dd1000e045800b000600746aa8014805b0f4c0168389214500b647b803f1169007606d800d0116002c228807500e200741378040803b189c15d806d0c1201a433f4003801a022c01680670006117428186cd004d000e006808b0c4e036c033801d0006107c320800b00c61b24366805b010a011c35081610bde193c14480611c3e022c0738052808f016c016804702ea07e419985ef006639b2031c00d00c50076016800d088a140c366801c80cf0034045803c80c3022c0058067057601842578bbf00050056006808b0016000c59080af002901be59e8bf117da14e45f5406d857635bc761406985120182010c00d0041019e005812c801323e44f28009125d0136005804c80cb274c57e897c80c7022c013403781161b240134003806e000a02fc07d00050176338800280b70d74001405784e2000a02acd190005014e67f800280a31194001403d807a000a01ac0350005013e548800280230044001404d80ae000a025c113000501265498002808f384400140458f82000a020c76f000500ee68980028073157400140338b5e000a016c591000500ae2d880028053133400140278ba6000a012c5950005008e2c980028043172c00140018002305c0e88bf2800305145f28c0f183a0704015844f180a00041378b6c803f126c0804007800e000a00ec80b0005006e08380028033002c042400f801600b400740179332000a00acdc9057618346bb400f806604ca004c541029a13642d381f107be1fe485b8a2705621d0435787250f3e080427b80470bfe008420a87030d29001e0149057081d001600184c90012000c0078015002e003c00a816f02ba1fcc1e38ddf1152009400386491f56006c0138a1d00b60014025801917960984573400580362f6c572800503a6159c2204007804a006c007801502de1fcc1e38ddf0b2a22a401381f50046001c0628ab317b6293c572808103a6149200bc00b036a014a007c8a9004e003c00b80ff00aa007400f802517b6074c2b38be0804b009c026401f81fe006c013802506ce081c00f401d9152009c00e801700aa02345ed4017801e22a4013801710ba002c01c803a803f159c0bb4005800a009c277801900e60aa45ed4017801e007c00b402390723474530401f811209b413b801f0172413a00fc27704da09ec7618bb2802f003c00f80b3197a00e40118016807302cc69a80ad197a165403f803900e5007e4548027000a006c00f8907004b2b9c1c48024803f009c00f400f8082003c42e4041800631dc007801b1152009c02a831d00ca2b9201dc01d17b5003e0078002807309bc09382231b2e05041fc401f997a20e2003c5950b62001a00dc01b00a2128c7cb87c8803716c46cb8221009e0e5c7cc4017804e275a007c00b04e100362b380028017002c00689e6801701ec4eb800f00060d4c47c8049003624bc375801f00160f4417b89e50712005a00dc01b0092003c00182f7008a01ba00fc0030b22173c007c555000500360018567001e000c00681250fc20172006c00b001a1504007805d1bf62792006c00309ae006c007801f001600340c3850f0382012401c8041139600ec01b846d0c0e33c421386a706a22914095403b8a1e0124007800d0016061c00f800309ae00e401d804080bb007c006800b0036020c47c909f12ba1d043928e7113bd010600d85e5166e2eac5d6848d13bd00e6005804900722e8401dc1c100ba34ac0bb40398006135c2e9800b0382012400d803708da181c0198cf10d9a109c1a88dfb02c22e8485281b6806f159c234401f80f6275c001800f04760034005801b05ee427c5828c810ee23c0c37585af0ba1003e17b800b001a006c03d89d71a720c8c1c289a2801b0124497400b8006159c00185cb000622a4005801f00821344006809100f6017c007845b0246037c072906b011d003e0018125001e023a006c091006e0494033800d010500de03d808b00be0f9c001803b0ba61b2416b84f11d1e048c01c401f8016000c454801f0ad601a409481250246000c00d803d007600dc1b48159018500de1948087068e0e8c1cd8ffd03be160a00fc8a90016010400184d7000607b40d0806302b200ec0368003191e007c2228036803f000c00f8a0680830104454404580f22572005c003115215ac00580750089002e45480030ad6012400d800b024a07b403b809186a6000a005c8a900ea22a403d800300be15ac02481ed00c6002c09c827309a204aa047c1ed00c611bc09c851a811b32f402f408b89a2000a041c07b13ad016608e805880fb154c014404b8616275a012c0251116012a02accbd00a901ee53e800280f324bc47c83d120dd01ce5718ded1a6d01be2e589de805342d4266802880db16bc1574061878a)) (q (ReplayFast.packedGroup 4 0x604580010006008407f89df00de005c13c801c80030084019808b000a1794009800d000611bc0358071000e0d8c00d857b0af2014401e803900160ba40008019023a0ad41528027073a00240bc801105d63efc0188da280230e841f38f1080130084002800306c61794159801b0af615e400582e91b9a007a001c0210066022c00285e5002617b400d857b0af20034028804b0072002c17480190d9a000c5ca85d50c9a1144099802f05660ad4057908b20e9001600d857b0af2022c019800d00a200f4025807b00320084454803900160ba40008005001204c4099825b140e038407680430d921b3401d802f1fc20dcc7868f0f01920fb45cf400980120014013811d00210026045800d000a012c375803300a201ec00c80211152002c00086730006001c82b812f0112002200fc00b04ad002601689d6800b022c0068021006600e40078427000a111c020805501da34a2002c019004222a40458033001a0144000807b001604c4076800f0072109c30390351b92006c174800500120192008c08b003d001627f87b30ba900060008011009a03ac22783a480030034024808b00961bac03d80370aee00644548005197a00d4015800b00060a4c0268a5720da03ac02b805f05d212cc67e844712c21fc400088cb12f2275c1c48a888003) (ReplayFast.packedGroup 2 0x5402e801b001a000c4eb8029004a23e400083d30046277c7a1873319021fdc00289e70b4e1b9c3398045019a3b944974005800200cc01189df0aea3d0c3998ebb125d000e4eb8cbd004a23e4000802313be11844c0400190ba022c019803900360014000800f0925))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24074 : (runProg 6 (evenMask 217) (s24074,get4 s24074 0) p24074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h46 h56 h62 h63 h80 h84 h92 h100 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have good : Claims4 f s24074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z6008,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1654 u92 92),(R (R Z7451 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z227 65),Z4980,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1012 20),Z6456,(R u20 Z1012 20),(R u20 Z1012 20)⟩,Z1925,(R u49 Z2895 49)⟩,⟨⟨Z354,Z5215,Z354,Z354⟩,⟨(R u20 Z1207 20),Z6796,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2182,Z3325⟩,⟨⟨Z512,(R (R (R (R Z5582 u56 56) u62 62) u120 120) u126 126),Z512,Z512⟩,⟨(R u20 Z1421 20),(R (R Z7188 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u109 Z2320 109),Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),Z6132,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1754 100),(R (R Z7478 u16 16) u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u49 Z2587 49)⟩,⟨⟨Z275,(R (R Z5038 u56 56) u120 120),Z275,Z275⟩,⟨Z1124,Z6536,Z1124,Z1124⟩,Z1976,Z2982⟩,⟨⟨Z383,(R (R Z5266 u62 62) u126 126),Z383,Z383⟩,⟨(R u29 Z1255 29),(R Z6833 u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2214,Z3393⟩,⟨⟨Z546,(R (R Z5641 u62 62) u126 126),Z546,Z546⟩,⟨(R u93 Z1489 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2383 45),Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z6276,Z936,Z936⟩,⟨(R u100 Z1845 100),Z7506,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u124 (R u100 Z2668 100) 124)⟩,⟨⟨Z294,(R (R Z5098 u56 56) u120 120),Z294,Z294⟩,⟨Z1147,Z6616,Z1147,Z1147⟩,(R (R (R Z2051 u36 36) u39 39) u56 56),(R Z3051 u127 127)⟩,⟨⟨(R u65 Z447 65),Z5447,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R (R Z6937 u16 16) u80 80),Z1328,Z1328⟩,Z2246,Z3462⟩,⟨⟨Z565,Z5718,Z565,Z565⟩,⟨(R u93 Z1528 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2456 u46 46),Z3763⟩⟩,⟨⟨⟨Z139,Z4910,Z139,Z139⟩,⟨(R u20 Z995 20),(R (R Z6332 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1862 100),Z7622,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2759 u62 62)⟩,⟨⟨(R u103 Z330 103),Z5141,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1183,(R (R Z6779 u16 16) u80 80),Z1183,Z1183⟩,(R u109 Z2116 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z495,Z5521,Z495,Z495⟩,⟨Z1400,(R (R Z7068 u16 16) u80 80),Z1400,Z1400⟩,(R u124 (R u100 Z2282 100) 124),Z3564⟩,⟨⟨Z595,(R (R Z5839 u56 56) u120 120),Z595,Z595⟩,⟨(R u93 Z1580 93),(R (R Z7427 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4740,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z718 u80 80),Z6024,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z7460 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u113 Z2552 113)⟩,⟨⟨Z247,(R (R Z4989 u62 62) u126 126),Z247,Z247⟩,⟨(R u93 Z1077 93),Z6472,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1936,(R u113 Z2927 113)⟩,⟨⟨Z360,Z5228,Z360,Z360⟩,⟨Z1215,Z6805,Z1215,Z1215⟩,Z2186,Z3337⟩,⟨⟨Z522,Z5599,Z522,Z522⟩,⟨(R u20 Z1430 20),(R (R Z7192 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2324 109),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4777,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z894 20),Z6184,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1765,(R (R Z7485 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2603 113)⟩,⟨⟨Z282,(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),Z282,Z282⟩,⟨Z1133,Z6552,Z1133,Z1133⟩,(R u103 Z2015 103),Z2992⟩,⟨⟨Z398,(R (R Z5294 u56 56) u120 120),Z398,Z398⟩,⟨(R u93 Z1281 93),Z6849,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2222,Z3422⟩,⟨⟨Z551,Z5657,Z551,Z551⟩,⟨(R u93 Z1495 93),(R Z7346 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2395 45),Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4845 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,(R (R Z6296 u16 16) u80 80),Z979,Z979⟩,⟨(R u100 Z1849 100),(R Z7519 u92 92),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u113 Z2708 113)⟩,⟨⟨Z298,Z5109,Z298,Z298⟩,⟨Z1158,Z6640,Z1158,Z1158⟩,(R u103 Z2058 103),(R u124 Z3083 124)⟩,⟨⟨Z466,Z5458,Z466,Z466⟩,⟨Z1353,(R (R Z6941 u16 16) u80 80),Z1353,Z1353⟩,(R (R Z2267 u36 36) u60 60),Z3467⟩,⟨⟨Z574,Z5732,Z574,Z574⟩,⟨(R u93 Z1534 93),(R (R Z7411 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2461 u16 16) u46 46),Z3773⟩⟩,⟨⟨⟨Z172,Z4931,Z172,Z172⟩,⟨(R u20 Z999 20),(R (R Z6344 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1866 100),(R Z7722 u92 92),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z334,Z5159,Z334,Z334⟩,⟨Z1194,(R (R Z6783 u16 16) u80 80),Z1194,Z1194⟩,(R Z2133 u97 97),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z499,(R (R Z5530 u62 62) u126 126),Z499,Z499⟩,⟨Z1404,(R (R Z7074 u16 16) u80 80),Z1404,Z1404⟩,(R u100 Z2286 100),Z3589⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1591 93),(R (R Z7433 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2511 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4753,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,Z6056,Z722,Z722⟩,⟨(R (R Z1733 u33 33) u36 36),(R (R Z7466 u16 16) u80 80),(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,(R u113 Z2556 113)⟩,⟨⟨Z261,Z5003,Z261,Z261⟩,⟨Z1107,(R Z6500 u92 92),Z1107,Z1107⟩,Z1963,Z2942⟩,⟨⟨Z369,Z5238,Z369,Z369⟩,⟨Z1235,Z6811,Z1235,Z1235⟩,Z2192,Z3352⟩,⟨⟨Z534,(R (R Z5604 u56 56) u120 120),Z534,Z534⟩,⟨(R u29 Z1474 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2356 109),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4806,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,Z6208,Z926,Z926⟩,⟨(R (R Z1789 u33 33) u36 36),Z7489,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u113 Z2613 113)⟩,⟨⟨Z286,Z5067,Z286,Z286⟩,⟨Z1139,Z6572,Z1139,Z1139⟩,(R u103 Z2024 103),(R u63 Z3016 63)⟩,⟨⟨(R Z404 u80 80),Z5420,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1293 93),Z6873,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2236,Z3434⟩,⟨⟨Z557,(R (R Z5676 u56 56) u120 120),Z557,Z557⟩,⟨Z1500,(R (R Z7399 u16 16) u80 80),Z1500,Z1500⟩,(R u109 Z2412 109),Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4857 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R (R Z6308 u16 16) u80 80) u92 92),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u100 Z1854 100),(R Z7578 u92 92),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2731⟩,⟨⟨Z305,Z5116,Z305,Z305⟩,⟨Z1171,Z6664,Z1171,Z1171⟩,(R u103 Z2065 103),(R u124 Z3095 124)⟩,⟨⟨Z476,(R (R Z5479 u62 62) u126 126),Z476,Z476⟩,⟨(R Z1357 u92 92),Z6961,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u124 Z2271 124),Z3512⟩,⟨⟨Z581,Z5738,Z581,Z581⟩,⟨(R u29 Z1556 29),(R (R Z7416 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2485 u80 80),Z3797⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4962 u56 56) u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z1003 20),(R Z6408 u92 92),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1871,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u103 Z341 103),(R (R Z5174 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1198,(R (R Z6787 u16 16) u80 80),Z1198,Z1198⟩,Z2152,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨⟨Z503,(R (R Z5538 u56 56) u120 120),Z503,Z503⟩,⟨(R Z1409 u92 92),(R (R Z7081 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3614⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5970 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1627 u16 16),(R (R (R Z7438 u16 16) u80 80) u92 92),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2522,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4764 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z748 u16 16),Z6076,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u100 Z1749 100),(R (R Z7472 u16 16) u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u49 Z2576 49)⟩,⟨⟨Z265,(R (R Z5008 u56 56) u120 120),Z265,Z265⟩,⟨Z1118,(R Z6516 u92 92),Z1118,Z1118⟩,Z1972,(R Z2970 u60 60)⟩,⟨⟨(R Z378 u16 16),(R (R Z5256 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1251 u120 120),(R Z6818 u92 92),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2205,Z3375⟩,⟨⟨Z542,Z5632,Z542,Z542⟩,⟨(R u93 Z1485 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2362 109),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4815,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z6248,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z7495,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,(R u113 Z2617 113)⟩,⟨⟨Z290,Z5089,Z290,Z290⟩,⟨Z1143,Z6592,Z1143,Z1143⟩,(R u103 Z2028 103),(R u124 Z3029 124)⟩,⟨⟨(R u65 Z434 65),Z5432,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,(R (R Z6932 u16 16) u80 80),Z1311,Z1311⟩,Z2240,Z3455⟩,⟨⟨Z561,(R (R Z5691 u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1505 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2435,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4892 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z991 20),(R (R Z6320 u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1858 100),(R Z7585 u92 92),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R Z323 u39 39),Z5127,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1178,(R (R Z6716 u16 16) u80 80),Z1178,Z1178⟩,(R u45 Z2084 45),(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨Z488,(R (R Z5495 u56 56) u120 120),Z488,Z488⟩,⟨Z1370,(R Z6982 u92 92),Z1370,Z1370⟩,(R u100 Z2277 100),Z3531⟩,⟨⟨(R Z588 u16 16),(R (R Z5798 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7422 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2491 49),Z3813⟩⟩,⟨⟨⟨Z194,Z4973,Z194,Z194⟩,⟨(R u20 Z1007 20),Z6428,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u109 Z1906 109),(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u103 Z345 103),(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u20 Z1202 20),(R (R Z6792 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R Z2159 u46 46),Z3320⟩,⟨⟨Z508,(R (R Z5568 u56 56) u120 120),Z508,Z508⟩,⟨(R u20 Z1415 20),(R Z7118 u92 92),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2316 109),Z3618⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5992,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1631 u16 16),(R (R Z7445 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u49 Z2526 49),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z6012,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z7452 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z232 65),Z4984,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z6460,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1927,(R u49 Z2907 49)⟩,⟨⟨Z356,(R (R Z5218 u56 56) u120 120),Z356,Z356⟩,⟨Z1209,Z6799,Z1209,Z1209⟩,Z2183,Z3326⟩,⟨⟨Z513,Z5587,Z513,Z513⟩,⟨(R u20 Z1424 20),(R (R Z7189 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2321 109),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4772,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z6144,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,(R (R Z7481 u16 16) u80 80),Z1755,Z1755⟩,(R u49 Z2589 49)⟩,⟨⟨Z276,(R (R Z5040 u62 62) u126 126),Z276,Z276⟩,⟨Z1128,Z6540,Z1128,Z1128⟩,(R u103 Z2009 103),(R u124 Z2986 124)⟩,⟨⟨Z385,Z5278,Z385,Z385⟩,⟨(R u29 Z1260 29),(R Z6836 u92 92),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2217,Z3395⟩,⟨⟨Z547,(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),Z547,Z547⟩,⟨(R u93 Z1490 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u63 (R u45 Z2385 45) 63),Z3715⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4836 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z941 20),Z6280,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1846 100),(R Z7512 u92 92),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2681⟩,⟨⟨Z295,(R (R Z5100 u62 62) u126 126),Z295,Z295⟩,⟨Z1148,Z6620,Z1148,Z1148⟩,(R (R (R Z2053 u36 36) u39 39) u56 56),(R u124 Z3079 124)⟩,⟨⟨Z455,Z5448,Z455,Z455⟩,⟨Z1341,(R (R Z6938 u16 16) u80 80),Z1341,Z1341⟩,Z2249,Z3463⟩,⟨⟨Z568,Z5719,Z568,Z568⟩,⟨(R u93 Z1529 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2457 u16 16) u46 46),Z3764⟩⟩,⟨⟨⟨Z141,(R (R Z4917 u56 56) u120 120),Z141,Z141⟩,⟨(R u20 Z996 20),(R (R Z6336 u16 16) u80 80),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1863 100),(R Z7637 u92 92),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z331,Z5142,Z331,Z331⟩,⟨Z1184,(R (R Z6780 u16 16) u80 80),Z1184,Z1184⟩,(R u109 Z2121 109),(R u63 Z3216 63)⟩,⟨⟨Z496,Z5525,Z496,Z496⟩,⟨Z1401,(R (R Z7070 u16 16) u80 80),Z1401,Z1401⟩,(R u100 Z2283 100),Z3572⟩,⟨⟨Z600,(R (R Z5841 u62 62) u126 126),Z600,Z600⟩,⟨(R u93 Z1581 93),(R (R Z7428 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2506 113),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z6028,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,(R (R Z7461 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2553 113)⟩,⟨⟨Z249,Z4991,Z249,Z249⟩,⟨(R u93 Z1082 93),Z6480,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1937,(R u113 Z2933 113)⟩,⟨⟨Z363,(R (R Z5231 u56 56) u120 120),Z363,Z363⟩,⟨(R u20 Z1218 20),Z6806,(R u20 Z1218 20),(R u20 Z1218 20)⟩,Z2187,Z3339⟩,⟨⟨Z524,Z5601,Z524,Z524⟩,⟨(R u29 Z1468 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2325 109),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4782 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z898 20),Z6188,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R Z7486 u16 16) u80 80),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,(R u113 Z2604 113)⟩,⟨⟨Z283,Z5058,Z283,Z283⟩,⟨Z1134,Z6556,Z1134,Z1134⟩,(R u103 Z2016 103),(R Z2997 u126 126)⟩,⟨⟨(R Z401 u80 80),(R (R Z5296 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z6856,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2225,Z3427⟩,⟨⟨Z554,(R (R Z5659 u56 56) u120 120),Z554,Z554⟩,⟨(R u93 Z1497 93),Z7370,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4847 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R (R Z6298 u16 16) u80 80),Z980,Z980⟩,⟨(R u100 Z1850 100),Z7547,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u113 Z2713 113)⟩,⟨⟨Z299,(R (R Z5111 u56 56) u120 120),Z299,Z299⟩,⟨Z1164,Z6644,Z1164,Z1164⟩,(R u103 Z2060 103),(R u124 Z3084 124)⟩,⟨⟨Z471,(R (R Z5460 u56 56) u120 120),Z471,Z471⟩,⟨(R Z1354 u92 92),(R (R Z6944 u16 16) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R Z2268 u36 36) u60 60),Z3489⟩,⟨⟨Z575,Z5733,Z575,Z575⟩,⟨Z1553,(R (R (R Z7412 u16 16) u80 80) u92 92),Z1553,Z1553⟩,Z2478,Z3793⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4935 u62 62) u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z1000 20),(R (R Z6346 u16 16) u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u100 Z1868 100),(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u103 Z335 103),(R (R Z5161 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1195,(R (R Z6784 u16 16) u80 80),Z1195,Z1195⟩,Z2136,Z3264⟩,⟨⟨Z500,Z5533,Z500,Z500⟩,⟨Z1406,(R (R Z7075 u16 16) u80 80),Z1406,Z1406⟩,(R u124 Z2287 124),Z3591⟩,⟨⟨(R Z615 u92 92),Z5956,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1593 93),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2512 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z6068,Z724,Z724⟩,⟨(R (R Z1734 u33 33) u36 36),(R (R Z7467 u16 16) u80 80),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R u113 Z2557 113)⟩,⟨⟨Z262,Z5005,Z262,Z262⟩,⟨Z1111,(R Z6504 u92 92),Z1111,Z1111⟩,Z1967,Z2946⟩,⟨⟨Z372,(R (R Z5243 u56 56) u120 120),Z372,Z372⟩,⟨Z1241,Z6812,Z1241,Z1241⟩,Z2197,Z3355⟩,⟨⟨Z536,Z5618,Z536,Z536⟩,⟨(R u29 Z1477 29),(R (R Z7201 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2357 109),Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4809 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,Z6212,Z927,Z927⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7490 u92 92),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u113 Z2614 113)⟩,⟨⟨Z287,(R (R Z5069 u56 56) u120 120),Z287,Z287⟩,⟨Z1140,Z6576,Z1140,Z1140⟩,(R u103 Z2025 103),(R u63 Z3018 63)⟩,⟨⟨(R Z405 u80 80),Z5426,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1299 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2237,Z3451⟩,⟨⟨Z558,(R (R Z5678 u62 62) u126 126),Z558,Z558⟩,⟨(R u29 Z1501 29),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4874 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z6310 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u100 Z1855 100),(R Z7580 u92 92),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2734⟩,⟨⟨Z308,Z5121,Z308,Z308⟩,⟨Z1172,Z6668,Z1172,Z1172⟩,(R u100 Z2069 100),(R u124 Z3099 124)⟩,⟨⟨Z477,Z5488,Z477,Z477⟩,⟨(R Z1359 u92 92),Z6964,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u100 Z2273 100),Z3514⟩,⟨⟨Z585,(R (R Z5739 u56 56) u120 120),Z585,Z585⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7417 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R Z2486 u80 80),Z3799⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4964 u62 62) u126 126),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z1004 20),Z6412,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R (R Z1894 u33 33) u39 39),Z2787⟩,⟨⟨(R u103 Z342 103),(R (R Z5176 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1199,(R (R Z6788 u16 16) u80 80),Z1199,Z1199⟩,Z2156,Z3317⟩,⟨⟨Z504,(R (R Z5540 u62 62) u126 126),Z504,Z504⟩,⟨(R Z1410 u92 92),Z7097,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2313 109),Z3615⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5980,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1628,(R (R (R Z7439 u16 16) u80 80) u92 92),Z1628,Z1628⟩,(R u49 Z2523 49),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4766 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z767,Z6080,Z767,Z767⟩,⟨(R u100 Z1750 100),(R (R Z7473 u16 16) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u49 Z2578 49)⟩,⟨⟨Z267,(R (R Z5010 u62 62) u126 126),Z267,Z267⟩,⟨Z1119,(R Z6524 u92 92),Z1119,Z1119⟩,Z1973,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z379 u16 16),Z5261,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1252 u84 84) u120 120),Z6823,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,Z2209,Z3382⟩,⟨⟨Z543,(R (R Z5634 u56 56) u120 120),Z543,Z543⟩,⟨(R u93 Z1486 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2364 109),Z3691⟩⟩,⟨⟨⟨Z88,Z4819,Z88,Z88⟩,⟨(R (R Z932 u81 81) u84 84),(R Z6252 u92 92),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u100 Z1800 100),Z7498,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2628⟩,⟨⟨Z291,Z5090,Z291,Z291⟩,⟨Z1144,Z6604,Z1144,Z1144⟩,(R u103 Z2029 103),(R u124 Z3033 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z5439 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R (R Z6934 u16 16) u80 80),Z1315,Z1315⟩,Z2241,Z3456⟩,⟨⟨Z562,(R (R Z5694 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1506 29),(R (R Z7404 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2440,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4896 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z992 20),(R (R Z6324 u16 16) u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1859 100),(R Z7587 u92 92),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R Z325 u39 39),Z5131,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1179,Z6724,Z1179,Z1179⟩,(R Z2107 u33 33),(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨Z489,(R (R Z5497 u62 62) u126 126),Z489,Z489⟩,⟨Z1376,(R Z6985 u92 92),Z1376,Z1376⟩,(R u124 Z2278 124),Z3536⟩,⟨⟨(R Z590 u16 16),(R (R Z5800 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2492 49),Z3818⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4975 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1008 20),Z6432,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u109 (R u103 Z1911 103) 109),(R u103 Z2829 103)⟩,⟨⟨(R u103 Z346 103),Z5209,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1203,Z6793,Z1203,Z1203⟩,Z2164,Z3321⟩,⟨⟨Z509,(R (R Z5570 u62 62) u126 126),Z509,Z509⟩,⟨Z1416,(R Z7121 u92 92),Z1416,Z1416⟩,(R u109 Z2317 109),Z3619⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5996,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1632 u16 16),(R (R Z7447 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u49 Z2527 49),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z6016,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1656 u80 80),(R (R Z7456 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z233 65),Z4985,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z6464,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1931,(R u49 Z2908 49)⟩,⟨⟨Z357,(R (R Z5220 u62 62) u126 126),Z357,Z357⟩,⟨(R u20 Z1212 20),Z6800,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2184,Z3333⟩,⟨⟨Z518,(R (R Z5594 u56 56) u120 120),Z518,Z518⟩,⟨Z1425,(R (R Z7190 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2322 109),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,Z6148,Z776,Z776⟩,⟨Z1756,(R (R Z7482 u16 16) u80 80),Z1756,Z1756⟩,(R u49 Z2591 49)⟩,⟨⟨Z277,(R (R Z5043 u56 56) u120 120),Z277,Z277⟩,⟨Z1131,Z6544,Z1131,Z1131⟩,(R u103 Z2010 103),(R u124 Z2987 124)⟩,⟨⟨Z391,(R (R Z5281 u56 56) u120 120),Z391,Z391⟩,⟨(R u29 Z1261 29),(R Z6838 u92 92),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2219,Z3397⟩,⟨⟨Z548,Z5654,Z548,Z548⟩,⟨(R u93 Z1492 93),(R (R Z7306 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2386 45),Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4838,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z942 20),(R (R Z6293 u16 16) u80 80),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u100 Z1847 100),(R Z7515 u92 92),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u49 Z2682 49)⟩,⟨⟨Z296,Z5103,Z296,Z296⟩,⟨Z1154,Z6632,Z1154,Z1154⟩,(R (R (R Z2055 u36 36) u39 39) u56 56),(R u124 Z3080 124)⟩,⟨⟨Z459,(R (R Z5452 u62 62) u126 126),Z459,Z459⟩,⟨Z1350,(R (R Z6939 u16 16) u80 80),Z1350,Z1350⟩,Z2255,Z3464⟩,⟨⟨Z569,(R (R Z5721 u56 56) u120 120),Z569,Z569⟩,⟨(R u93 Z1531 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2458 u16 16) u46 46),Z3765⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4919 u62 62) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z997 20),(R (R Z6340 u16 16) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1864 100),Z7672,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2770⟩,⟨⟨Z332,(R (R Z5144 u56 56) u120 120),Z332,Z332⟩,⟨Z1186,(R (R Z6781 u16 16) u80 80),Z1186,Z1186⟩,(R u109 Z2122 109),(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z497,Z5526,Z497,Z497⟩,⟨Z1402,(R (R Z7072 u16 16) u80 80),Z1402,Z1402⟩,(R u124 Z2284 124),Z3574⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1582 93),(R (R Z7429 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2507 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4749 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),Z6036,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1729,(R (R Z7462 u16 16) u80 80),Z1729,Z1729⟩,(R u113 Z2554 113)⟩,⟨⟨Z255,Z4996,Z255,Z255⟩,⟨(R u93 Z1083 93),Z6492,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1940,(R u113 Z2934 113)⟩,⟨⟨Z365,(R (R Z5233 u62 62) u126 126),Z365,Z365⟩,⟨Z1229,(R Z6807 u92 92),Z1229,Z1229⟩,Z2188,Z3347⟩,⟨⟨Z525,Z5602,Z525,Z525⟩,⟨(R u29 Z1469 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2326 109),Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z900,(R Z6192 u92 92),Z900,Z900⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R Z7487 u16 16) u80 80),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,(R u113 Z2605 113)⟩,⟨⟨Z284,Z5061,Z284,Z284⟩,⟨Z1135,Z6560,Z1135,Z1135⟩,(R u103 Z2021 103),Z2999⟩,⟨⟨Z402,(R (R Z5301 u62 62) u126 126),Z402,Z402⟩,⟨(R u93 Z1287 93),Z6864,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2231,Z3432⟩,⟨⟨Z555,(R (R Z5661 u62 62) u126 126),Z555,Z555⟩,⟨(R u93 Z1498 93),Z7378,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2409 109),Z3729⟩⟩,⟨⟨⟨Z113,Z4852,Z113,Z113⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z6300 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u100 Z1851 100),(R Z7567 u92 92),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u113 Z2714 113)⟩,⟨⟨Z300,(R (R Z5113 u62 62) u126 126),Z300,Z300⟩,⟨Z1167,Z6648,Z1167,Z1167⟩,(R u103 (R u100 Z2061 100) 103),(R u124 Z3089 124)⟩,⟨⟨Z472,(R (R Z5462 u62 62) u126 126),Z472,Z472⟩,⟨(R Z1355 u92 92),(R (R Z6945 u16 16) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2269,Z3506⟩,⟨⟨Z579,(R (R Z5734 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1554 29),(R (R Z7413 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2483 u80 80),Z3794⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4959,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z1001 20),(R (R Z6348 u16 16) u80 80),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u100 Z1869 100),(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u103 Z336 103),(R (R Z5163 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1196,(R (R Z6785 u16 16) u80 80),Z1196,Z1196⟩,Z2150,(R u63 Z3274 63)⟩,⟨⟨Z501,Z5535,Z501,Z501⟩,⟨(R Z1407 u92 92),(R (R Z7077 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u124 (R u100 Z2288 100) 124),Z3595⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5960,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1604 u127 127),(R (R (R Z7436 u16 16) u80 80) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2515 113),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z6072,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1735 u33 33) u36 36),(R (R Z7468 u16 16) u80 80),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R u113 Z2558 113)⟩,⟨⟨Z263,Z5006,Z263,Z263⟩,⟨Z1116,(R Z6508 u92 92),Z1116,Z1116⟩,Z1969,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z374 u16 16),(R (R Z5245 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6815,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2198,Z3359⟩,⟨⟨Z539,(R (R Z5621 u56 56) u120 120),Z539,Z539⟩,⟨(R (R u29 Z1483 29) u61 61),Z7212,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2359 109),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4811 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z929,Z6216,Z929,Z929⟩,⟨(R u103 (R u100 Z1796 100) 103),Z7491,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R u113 Z2615 113)⟩,⟨⟨Z288,(R (R Z5071 u62 62) u126 126),Z288,Z288⟩,⟨Z1141,Z6580,Z1141,Z1141⟩,(R u103 Z2026 103),(R Z3023 u60 60)⟩,⟨⟨Z406,(R (R Z5427 u56 56) u120 120),Z406,Z406⟩,⟨(R Z1304 u81 81),(R (R Z6902 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2238,Z3452⟩,⟨⟨Z559,Z5687,Z559,Z559⟩,⟨(R u29 Z1502 29),(R (R Z7401 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2421 109),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4885 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u81 81),(R (R Z6312 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u100 Z1856 100),(R Z7581 u92 92),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2744⟩,⟨⟨Z314,(R (R Z5123 u56 56) u120 120),Z314,Z314⟩,⟨Z1173,Z6672,Z1173,Z1173⟩,Z2071,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z478,(R (R Z5490 u56 56) u120 120),Z478,Z478⟩,⟨Z1360,Z6968,Z1360,Z1360⟩,(R u124 Z2274 124),Z3527⟩,⟨⟨(R Z586 u16 16),(R (R Z5741 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z7418 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2487 u80 80),Z3810⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4967,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z1005 20),Z6420,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u109 (R u103 Z1899 103) 109),(R u63 Z2802 63)⟩,⟨⟨Z343,(R (R Z5179 u56 56) u120 120),Z343,Z343⟩,⟨Z1200,(R (R Z6790 u16 16) u80 80),Z1200,Z1200⟩,(R Z2157 u46 46),Z3318⟩,⟨⟨Z506,(R (R Z5555 u56 56) u120 120),Z506,Z506⟩,⟨(R Z1411 u92 92),Z7100,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2314 109),Z3616⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5984,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1629 u16 16),(R (R (R Z7442 u16 16) u80 80) u92 92),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2524 49),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),Z6084,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1751 100),(R (R Z7474 u16 16) u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u49 Z2579 49)⟩,⟨⟨Z269,(R (R Z5025 u56 56) u120 120),Z269,Z269⟩,⟨Z1121,(R Z6528 u92 92),Z1121,Z1121⟩,Z1974,(R u124 Z2975 124)⟩,⟨⟨Z380,Z5262,Z380,Z380⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z6829 u92 92),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,Z2211,Z3385⟩,⟨⟨Z544,(R (R Z5636 u62 62) u126 126),Z544,Z544⟩,⟨(R u93 Z1487 93),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2381 u126 126),Z3704⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4822 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z6256,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u103 Z1808 103),Z7500,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,⟨⟨Z292,Z5091,Z292,Z292⟩,⟨Z1145,Z6608,Z1145,Z1145⟩,Z2030,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5441 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1323,Z1323⟩,Z2242,Z3458⟩,⟨⟨Z563,(R (R Z5696 u62 62) u126 126),Z563,Z563⟩,⟨(R u29 Z1508 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2441,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z993 20),(R (R Z6326 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1860 100),Z7605,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2757 u56 56)⟩,⟨⟨Z328,Z5132,Z328,Z328⟩,⟨Z1180,(R (R Z6733 u16 16) u80 80),Z1180,Z1180⟩,(R u109 Z2110 109),(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨Z491,(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),Z491,Z491⟩,⟨Z1381,(R Z6989 u92 92),Z1381,Z1381⟩,(R u100 Z2279 100),Z3540⟩,⟨⟨(R Z591 u16 16),(R (R Z5803 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7424 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2495 49),Z3820⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4977 u62 62) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z1009 20),Z6436,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u109 (R u103 Z1912 103) 109),(R u103 Z2832 103)⟩,⟨⟨Z347,Z5211,Z347,Z347⟩,⟨Z1204,Z6794,Z1204,Z1204⟩,Z2170,Z3323⟩,⟨⟨Z510,(R (R Z5573 u56 56) u120 120),Z510,Z510⟩,⟨(R u20 Z1418 20),(R Z7125 u92 92),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2318 109),Z3620⟩,⟨⟨Z671,Z6000,Z671,Z671⟩,⟨Z1641,(R (R Z7448 u16 16) u80 80),Z1641,Z1641⟩,(R u49 Z2528 49),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z714,Z6020,Z714,Z714⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z7459 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2551 113)⟩,⟨⟨Z244,(R (R Z4987 u56 56) u120 120),Z244,Z244⟩,⟨(R u93 Z1076 93),Z6468,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1934,(R u113 Z2921 113)⟩,⟨⟨Z359,Z5224,Z359,Z359⟩,⟨(R u20 Z1213 20),Z6803,(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2185,Z3335⟩,⟨⟨Z519,(R (R Z5596 u62 62) u126 126),Z519,Z519⟩,⟨(R u20 Z1427 20),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2323 109),Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z6152,Z883,Z883⟩,⟨(R Z1763 u97 97),(R (R Z7484 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2602 113)⟩,⟨⟨Z281,(R (R Z5045 u62 62) u126 126),Z281,Z281⟩,⟨Z1132,Z6548,Z1132,Z1132⟩,(R u103 Z2013 103),(R u124 Z2988 124)⟩,⟨⟨Z392,(R (R Z5283 u62 62) u126 126),Z392,Z392⟩,⟨(R Z1278 u17 17),Z6841,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2220,Z3399⟩,⟨⟨Z550,Z5656,Z550,Z550⟩,⟨(R u93 Z1493 93),Z7325,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4842,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z962 u17 17),(R (R Z6294 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u100 Z1848 100),(R Z7516 u92 92),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u49 Z2693 49)⟩,⟨⟨Z297,Z5104,Z297,Z297⟩,⟨Z1155,Z6636,Z1155,Z1155⟩,(R u103 (R u100 Z2057 100) 103),(R u124 Z3081 124)⟩,⟨⟨Z465,Z5457,Z465,Z465⟩,⟨Z1352,(R (R Z6940 u16 16) u80 80),Z1352,Z1352⟩,(R (R Z2266 u36 36) u60 60),Z3465⟩,⟨⟨Z573,(R (R Z5723 u62 62) u126 126),Z573,Z573⟩,⟨(R u93 Z1532 93),(R (R Z7410 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2459 u16 16) u46 46),Z3767⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4926,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z998 20),(R (R Z6342 u16 16) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1865 100),(R Z7705 u92 92),(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2779⟩,⟨⟨(R u103 Z333 103),(R (R Z5146 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1193,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1193,Z1193⟩,(R u109 Z2128 109),(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z498,(R (R Z5528 u56 56) u120 120),Z498,Z498⟩,⟨Z1403,(R (R Z7073 u16 16) u80 80),Z1403,Z1403⟩,(R u124 (R u100 Z2285 100) 124),Z3575⟩,⟨⟨(R Z613 u80 80),(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7432 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2508 113),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4751,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z6052,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1730,(R (R Z7463 u16 16) u80 80),Z1730,Z1730⟩,(R u113 Z2555 113)⟩,⟨⟨Z256,(R (R Z5000 u62 62) u126 126),Z256,Z256⟩,⟨Z1095,(R Z6496 u92 92),Z1095,Z1095⟩,Z1943,(R u113 Z2939 113)⟩,⟨⟨Z366,Z5236,Z366,Z366⟩,⟨Z1230,Z6808,Z1230,Z1230⟩,Z2189,Z3351⟩,⟨⟨Z531,Z5603,Z531,Z531⟩,⟨(R u29 Z1470 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2328 109),Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z908 u17 17),Z6200,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R Z7488 u16 16) u80 80),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,(R u113 Z2612 113)⟩,⟨⟨Z285,Z5062,Z285,Z285⟩,⟨Z1137,Z6564,Z1137,Z1137⟩,(R u103 Z2022 103),(R u63 Z3011 63)⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1292 93),Z6866,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2235,Z3433⟩,⟨⟨Z556,Z5673,Z556,Z556⟩,⟨(R u93 Z1499 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4855 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z6304 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u100 Z1853 100),Z7572,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u113 Z2719 113)⟩,⟨⟨Z302,Z5115,Z302,Z302⟩,⟨Z1169,Z6656,Z1169,Z1169⟩,(R u103 (R u100 Z2063 100) 103),(R u124 Z3090 124)⟩,⟨⟨Z475,(R (R Z5477 u56 56) u120 120),Z475,Z475⟩,⟨(R Z1356 u92 92),Z6952,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u100 Z2270 100),Z3508⟩,⟨⟨Z580,(R (R Z5736 u62 62) u126 126),Z580,Z580⟩,⟨(R u29 Z1555 29),(R (R Z7415 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2484 u80 80),Z3795⟩⟩,⟨⟨⟨Z178,Z4960,Z178,Z178⟩,⟨(R u20 Z1002 20),Z6404,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u100 Z1870 100),(R Z2785 u126 126)⟩,⟨⟨Z340,Z5172,Z340,Z340⟩,⟨Z1197,(R (R Z6786 u16 16) u80 80),Z1197,Z1197⟩,Z2151,(R u124 Z3309 124)⟩,⟨⟨Z502,Z5536,Z502,Z502⟩,⟨(R Z1408 u92 92),(R (R Z7080 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2306 45),Z3613⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5968,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1606,(R (R (R Z7437 u16 16) u80 80) u92 92),Z1606,Z1606⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4757,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z747 u16 16),Z6074,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z7469 u16 16) u80 80),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2574⟩,⟨⟨Z264,Z5007,Z264,Z264⟩,⟨Z1117,(R Z6512 u92 92),Z1117,Z1117⟩,Z1971,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R Z377 u16 16),(R (R Z5254 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1250 u84 84) u120 120),Z6817,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,Z2199,Z3373⟩,⟨⟨Z541,(R (R Z5623 u62 62) u126 126),Z541,Z541⟩,⟨(R u93 Z1484 93),Z7213,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2360 109),Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4814,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z6220,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z7494,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R u113 Z2616 113)⟩,⟨⟨Z289,Z5088,Z289,Z289⟩,⟨Z1142,Z6584,Z1142,Z1142⟩,(R u103 Z2027 103),(R u124 Z3028 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5429 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z6925,Z1307,Z1307⟩,Z2239,Z3454⟩,⟨⟨Z560,(R (R Z5689 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1503 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4887 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z990 20),(R (R Z6316 u16 16) u80 80),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1857 100),(R Z7582 u92 92),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2753⟩,⟨⟨Z317,(R (R Z5125 u62 62) u126 126),Z317,Z317⟩,⟨Z1175,Z6680,Z1175,Z1175⟩,(R u100 Z2074 100),(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨Z486,(R (R Z5492 u62 62) u126 126),Z486,Z486⟩,⟨Z1368,Z6970,Z1368,Z1368⟩,(R u124 (R u100 Z2276 100) 124),Z3528⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2490 49),Z3811⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4972,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1006 20),Z6424,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u109 Z1905 109),(R u63 Z2805 63)⟩,⟨⟨(R u103 Z344 103),(R (R Z5181 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1201,(R (R Z6791 u16 16) u80 80),Z1201,Z1201⟩,(R Z2158 u46 46),Z3319⟩,⟨⟨Z507,Z5566,Z507,Z507⟩,⟨Z1414,Z7104,Z1414,Z1414⟩,(R u109 Z2315 109),Z3617⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5988 u92 92),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1630 u16 16),(R (R (R Z7443 u16 16) u80 80) u92 92),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2525 49),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4770,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),Z6108,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1753 100),(R (R Z7477 u16 16) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u49 Z2586 49)⟩,⟨⟨Z270,(R (R Z5027 u62 62) u126 126),Z270,Z270⟩,⟨Z1122,(R Z6532 u92 92),Z1122,Z1122⟩,Z1975,(R u124 Z2976 124)⟩,⟨⟨Z382,(R (R Z5264 u56 56) u120 120),Z382,Z382⟩,⟨Z1254,(R Z6832 u92 92),Z1254,Z1254⟩,Z2212,Z3392⟩,⟨⟨Z545,(R (R Z5639 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1488 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2382,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4824 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z934 u81 81),Z6272,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u103 Z1809 103),Z7503,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 (R u100 Z2662 100) 124)⟩,⟨⟨Z293,Z5096,Z293,Z293⟩,⟨Z1146,Z6612,Z1146,Z1146⟩,Z2045,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z446 65),Z5443,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z6936 u16 16) u80 80),Z1327,Z1327⟩,Z2243,Z3460⟩,⟨⟨Z564,(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),Z564,Z564⟩,⟨(R u93 Z1527 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2452,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4908,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z994 20),(R (R Z6328 u16 16) u80 80),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1861 100),Z7611,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z329,(R (R Z5136 u62 62) u126 126),Z329,Z329⟩,⟨Z1181,(R (R Z6749 u16 16) u80 80),Z1181,Z1181⟩,(R u109 Z2115 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z492,(R (R Z5519 u62 62) u126 126),Z492,Z492⟩,⟨Z1383,(R (R Z7038 u16 16) u80 80),Z1383,Z1383⟩,Z2281,Z3559⟩,⟨⟨Z593,(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),Z593,Z593⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7426 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2499 49),Z3821⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4979,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1010 20),(R Z6452 u92 92),(R u20 Z1010 20),(R u20 Z1010 20)⟩,Z1924,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z353,Z5213,Z353,Z353⟩,⟨(R u20 Z1206 20),(R Z6795 u92 92),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2179,Z3324⟩,⟨⟨Z511,(R (R Z5575 u62 62) u126 126),Z511,Z511⟩,⟨Z1419,(R (R Z7173 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2319 109),Z3632⟩,⟨⟨(R Z692 u16 16),Z6004,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z7450 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u49 Z2530 49),Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24074 ok24074)
