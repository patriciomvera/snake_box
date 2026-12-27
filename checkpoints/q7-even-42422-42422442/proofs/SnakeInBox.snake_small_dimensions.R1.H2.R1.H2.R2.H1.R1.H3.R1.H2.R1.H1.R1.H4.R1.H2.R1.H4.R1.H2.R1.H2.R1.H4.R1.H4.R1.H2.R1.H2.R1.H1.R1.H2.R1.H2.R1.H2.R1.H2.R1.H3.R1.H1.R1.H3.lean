import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 4362330137) (lf 774702704026288152) (lf 4362330137) (lf 4362330137)) (node (lf 4362575917) (lf 7896125303430559924288) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 9076590807967389319204) (lf 6375989279) (lf 6375989279))) (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 7527046288075924013086) (lf 15771984011) (lf 15771984011)) (node (lf 15369543813) (lf 7969741112153366380552) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 7969930279830390702118) (lf 6912794663) (lf 6912794663))) (node (node (lf 11879440521) (lf 107213926793256) (lf 11879440521) (lf 11879440521)) (node (lf 3288719405) (lf 100063880069160) (lf 3288719405) (lf 3288719405)) (node (lf 44535523106831) (lf 6051207674188580175886) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329169461) (lf 1153051259327840312) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 963877535526600768) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505339063) (lf 819750798014988334) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 7674584207470803320854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 7527082313574408159256) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 8265096220299510841420) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 8781532974780047196196) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 2885804043) (lf 810731500307120152) (lf 2885804043) (lf 2885804043)) (node (lf 95119232770189) (lf 810734799580200990) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143175) (lf 7969822176946659196936) (lf 15638143175) (lf 15638143175)) (node (lf 16040943819) (lf 7305739412282139934768) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 864785697394393132) (lf 5570224147) (lf 5570224147)) (node (lf 7717969971) (lf 7084333445201925619756) (lf 7717969971) (lf 7717969971)) (node (lf 1712333) (lf 6789194530728616263694) (lf 1712333) (lf 1712333)) (node (lf 16577650871) (lf 1062977068696698950) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 116553870327875) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 7896161322331974303790) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 9002803823975835500566) (lf 6510288921) (lf 6510288921)) (lf 3277089))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 56628003282983) (lf 8265006119719660945432) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691389105) (lf 1098959681194197012) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 1153035864822644772) (lf 1925351) (lf 1925351))) (node (node (lf 13758472331) (lf 1008889885857701912) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 864777998195752990) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044953874766004360) (lf 8781623031379431981064) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1067481769849749676) (lf 1044953872617635888) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295408787) (lf 95668451000366) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025198314593337380) (lf 7527136367765052981292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 6493992585651732906004) (lf 48933972254741) (lf 48933972254741)) (node (lf 114852565098911132447113276) (lf 9076861052532334362712) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119307280507029) (lf 117656066375747) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543129) (lf 918833285265195060) (lf 4362543129) (lf 4362543129)) (node (lf 761883) (lf 1044953870872805398) (lf 761883) (lf 761883)) (lf 3408175))) (node (node (node (lf 1543626759) (lf 3375473) (lf 1543626759) (lf 1543626759)) (node (lf 26940786663433) (lf 1008889887736987672) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 6789077433839769534472) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 9076897052742051069988) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 918823944785068062) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458762415) (lf 918828887084204072) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 1044925282898968588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 202317522370608) (lf 7674728341350577111096) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 47830836371475) (lf 98964368547892) (lf 47830836371475) (lf 47830836371475)) (node (lf 6936804533563976614036) (lf 8265105209906579554348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 8707691946493453205524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443)) (node (node (lf 12684796045) (lf 774702701744554008) (lf 12684796045) (lf 12684796045)) (node (lf 1007677) (lf 7896071254737473241142) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 7305658340891777351716) (lf 8389402717) (lf 8389402717)) (lf 3506491)))) (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 158333969612824) (lf 774702707113295896) (lf 158333969612824) (lf 158333969612824)) (node (lf 8389107757) (lf 963875879145553984) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 7674674287159932289060) (lf 1827031) (lf 1827031))) (node (node (lf 1188972292462395396) (lf 3506557) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 24741897609229) (lf 8264916051025648255006) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664488512300269574) (lf 1153012773199069192) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 1153035864956862502) (lf 15638257831) (lf 15638257831))) (node (node (lf 14026907785) (lf 100066497314856) (lf 14026907785) (lf 14026907785)) (node (lf 35737416605737) (lf 954875276826345512) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028197523471) (lf 6789140487533087719438) (lf 61028197523471) (lf 61028197523471)) (node (lf 1103514964915290292) (lf 1153030369411907652) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145159) (lf 105564056027200) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418983) (lf 7896071250339426730030) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 8781388851895389683734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260687))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 8264952076524132401176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 1008918475039309900) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 7969885242734605287460) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 864774695835664408) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 810734802667208734) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077637) (lf 1153022668803866632) (lf 15638077637) (lf 15638077637)) (node (lf 8389501035) (lf 8707691961886615994416) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8264925065921484406828) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8707836058382994440206) (lf 5839167571) (lf 5839167571)) (node (lf 7986683961) (lf 8707836094666878156880) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846103) (lf 123156241842254) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543159) (lf 963865986091106350) (lf 4362543159) (lf 4362543159)) (node (lf 119311441764505) (lf 1044936278686498838) (lf 119311441764505) (lf 119311441764505)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7896125281440327368728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 1108015258624950299) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 9002983975657512042532) (lf 1990891) (lf 1990891))) (node (node (lf 11610988677) (lf 107212585271320) (lf 11610988677) (lf 11610988677)) (node (lf 61026184060943) (lf 8265060166213724373022) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 9003074032256896827400) (lf 15772262603) (lf 15772262603)) (node (lf 7449927727) (lf 1062977067220303920) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190661) (lf 1008913530592428078) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 8265006130714777223212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 6494001592850987663380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248936127) (lf 1099008067020685420) (lf 17248936127) (lf 17248936127))) (node (node (lf 101715094446217) (lf 711652306692849688) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 918833288352202804) (lf 101717107974297) (lf 101717107974297)) (node (lf 679963) (lf 9076770944255903072278) (lf 679963) (lf 679963)) (lf 3391797))) (node (node (node (lf 4765048839) (lf 3506545) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 819741997224230942) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 6125057697579801018376) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 7969786164642314584102) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593105863866925062) (lf 86866653634590) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384971407) (lf 94566321848360) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 6789194529629104635916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 1044949475107930168) (lf 1990771) (lf 1990771))) (node (node (lf 84023517546404981246148614) (lf 954863182198366262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 7084360467899201519662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 1044949472692011028) (lf 65426915254343) (lf 65426915254343)) (lf 3482023)) (node (node (lf 14765490324) (lf 864774695634141208) (lf 14765490324) (lf 14765490324)) (node (lf 417835) (lf 7822338321638029361206) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 8707610890496253411364) (lf 15101305045) (lf 15101305045)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 7527055291976643887128) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 8265096213702441074752) (lf 12685058221) (lf 12685058221)) (node (lf 6510338137) (lf 8781478931584518651940) (lf 6510338137) (lf 6510338137))) (node (node (lf 10268778631) (lf 711652308504789016) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 7527055295275178770462) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 7674638242969750470664) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 1062977066549215270) (lf 16577781959) (lf 16577781959))) (node (node (lf 114358739894408) (lf 10939383848) (lf 114358739894408) (lf 114358739894408)) (node (lf 106114751783085) (lf 123151745400872) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644899552838074382) (lf 7969732108252646506510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896983) (lf 9003074065242245660740) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026202252887867526) (lf 954875276826345539) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 7822338317239982850094) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 7674593214670058078230) (lf 5973401685) (lf 5973401685)) (lf 3162391))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 819738700300075032) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 1008923970718318670) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 9002902910864219226148) (lf 843843) (lf 843843))) (node (node (lf 13624500363) (lf 918841536568459288) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 7822239229252087496734) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143185) (lf 8707754990291166740488) (lf 15638143185) (lf 15638143185)) (node (lf 68726792429613) (lf 1153029268558086192) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 810742496161595436) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916691) (lf 8781713106670514438158) (lf 14295916691) (lf 14295916691)) (node (lf 1693418338862694456) (lf 1099005866386817104) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759285257) (lf 963886874261880899) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 8264961099116549947444) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272277) (lf 7674728322658879438870) (lf 15101272277) (lf 15101272277)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652258) (lf 963853888912998424) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1153027620231151800) (lf 7674476113383164837896) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1071984265669754916) (lf 1990819) (lf 1990819))) (node (node (lf 13758734477) (lf 774706001822973982) (lf 13758734477) (lf 13758734477)) (node (lf 91277957880799342247591950) (lf 1008893184392675358) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388921925) (lf 6051171644292049518604) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 140753059053616) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408773) (lf 878307492533633076) (lf 14295408773) (lf 14295408773)) (node (lf 103916265447589) (lf 8265060173910305767468) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 6789194534027151147028) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753998954686) (lf 140753864818804) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 828746454143238280) (lf 6715326495137909162008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 98964368638004) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 140753058840598) (lf 1810635) (lf 1810635)) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 954849988058611742) (lf 3154485291) (lf 3154485291)) (node (lf 11953940561512599404548) (lf 7969732104954111623176) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1153018272770555942) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 963857187447791646) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 864790088797028392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 7674737324360576057356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 8707836081472738623544) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 918839882200670272) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 7896017207143898185774) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 140753058824212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529)) (node (node (lf 2080563215) (lf 963853888912687128) (lf 2080563215) (lf 2080563215)) (node (lf 1548467) (lf 963870381587415094) (lf 1548467) (lf 1548467)) (node (lf 1810645) (lf 7231916400593078714404) (lf 1810645) (lf 1810645)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 8264925054926368129048) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 1008911877969543232) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490649) (lf 7674728330355460833316) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10268778629) (lf 774702703288090648) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307602444) (lf 783713204902936606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15637995717) (lf 8781442887394336833544) (lf 15637995717) (lf 15637995717)) (node (lf 1925227) (lf 9076861025044543668262) (lf 1925227) (lf 1925227))) (node (node (lf 114361021595784) (lf 10939760680) (lf 114361021595784) (lf 114361021595784)) (node (lf 105564995961004) (lf 1008923970718318632) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223439) (lf 9002749776382260445198) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 8707800060372300988486) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910037) (lf 1008918479804039244) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 954858784151945262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 7969786155846221561878) (lf 5973401625) (lf 5973401625)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 7527136356769936703512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581121) (lf 963886876812034132) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8707800041680603316260) (lf 1925349) (lf 1925349))) (node (node (lf 1207006482449645572) (lf 954870333587488792) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8707709976289488486564) (lf 864777995108745246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882010476680) (lf 8781587002582412951560) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 130307833233612) (lf 8707800048277673082928) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268876947) (lf 94566322036780) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864357) (lf 810742499248603180) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972369477) (lf 6493929535256949604372) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020088513050675347548) (lf 1153051260938453072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5973155865) (lf 116556554731587) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 7822284277342989189172) (lf 3825639465) (lf 3825639465)) (node (lf 1008925627905638552) (lf 1044949472826228758) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3440941))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 8265096191712208519192) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 6789068426640514777096) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 9003074047650059616292) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 810734798842003486) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 954849990743326750) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 7231862344203410636812) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976881) (lf 9076870037741356564528) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 963869282075697204) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 94566322126892) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 8781442893991406600212) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248813248) (lf 1153052362329145452) (lf 17248813248) (lf 17248813248))) (node (node (lf 972878684850651272) (lf 7822131139562495524888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 8265105214304626065460) (lf 516157) (lf 516157)) (node (lf 122060556353738) (lf 1153052356557783062) (lf 122060556353738) (lf 122060556353738)) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 6420241643651337650206) (lf 11611234443) (lf 11611234443)) (node (lf 15369609413) (lf 1153011673687425032) (lf 15369609413) (lf 15369609413)) (node (lf 7449927751) (lf 8707691956389057855526) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 89620801880094) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 864791188308672552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 140753058758668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 1099005864776204344) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615582834823) (lf 107215269249088) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957911) (lf 7527091332868290822190) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 6125057705276382412822) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 104464276177038) (lf 6641602569237720039448) (lf 104464276177038) (lf 104464276177038)) (node (lf 1466539) (lf 8265105215404137693238) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 1044931881579446308) (lf 6510338127) (lf 6510338127)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 6509813785) (lf 7822194189957278826520) (lf 6509813785) (lf 6509813785)) (node (lf 8389140541) (lf 8265060184905422045248) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1153018272636338212) (lf 15101321431) (lf 15101321431))) (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (node (lf 8633859947400709554314) (lf 774706002561171486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172895966150788) (lf 1044926382142177288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1044949473899970598) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026924169) (lf 95668450738216) (lf 14026924169) (lf 14026924169)) (node (lf 35737416622121) (lf 963875879145439272) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 8707538820807587446798) (lf 61028331806735) (lf 61028331806735)) (node (lf 134706416615636) (lf 1153055657374416952) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100615985488007) (lf 1008911876090232867) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 7527136368864564609070) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 7969732112650693017622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 810731501045317656) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 954875279510765644) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 9002893903664964468772) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5033287691) (lf 819738699561877528) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125925) (lf 7822230222052832739358) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564253833) (lf 1044936277746974728) (lf 14564253833) (lf 14564253833)) (node (lf 16040943787) (lf 7674674293757002055728) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 864785690951942188) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 7527055302971760164908) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 7674638246268285353998) (lf 15101206733) (lf 15101206733)) (node (lf 1112522164304265398) (lf 140753059233862) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972893719) (lf 117653516173347) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 8265096203806836424750) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565912) (lf 1153018271696814102) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 864774699660869656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 141300197744825) (lf 1062963868517138459) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 1044953871812329508) (lf 1990887) (lf 1990887))) (node (node (lf 11610988683) (lf 1008913529116033048) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 918821190637289502) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1062977064535949320) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 8707836077074692112432) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10268876933) (lf 954858784151855150) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337364) (lf 864785691690139692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7305649324896429572116) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001711) (lf 1153051261475323992) (lf 17249001711) (lf 17249001711))) (node (node (lf 101715094462601) (lf 123156242071648) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825541145) (lf 7822338320538517733428) (lf 3825541145) (lf 3825541145)) (node (lf 778323) (lf 8707836062781040951318) (lf 778323) (lf 778323)) (lf 3506479))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 774706000279437342) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 7674521149379438624776) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 6789194543922755797030) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863667727) (lf 918821190502998046) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 954857684640038952) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 8707601870102859120652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657385143260282928) (lf 8707746009480191049784) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 47832447049751) (lf 107214464319540) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 963864886579478572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 9002893894868871446548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326211)) (node (node (lf 14832279693) (lf 783709901133512728) (lf 14832279693) (lf 14832279693)) (node (lf 516147) (lf 8265006136212335362102) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 7674593222366639472676) (lf 6241820749) (lf 6241820749)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 158336117096472) (lf 6641611576436974796824) (lf 158336117096472) (lf 158336117096472)) (node (lf 12953559221) (lf 1008911876090347584) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 7969822192339821985828) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055082509) (lf 774706005648179230) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736546106338197510) (lf 6789194527430081380360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577847527) (lf 1044953871946547238) (lf 16577847527) (lf 16577847527))) (node (node (lf 14027202701) (lf 105564055535656) (lf 14027202701) (lf 14027202701)) (node (lf 3288703017) (lf 963882476215304232) (lf 3288703017) (lf 3288703017)) (node (lf 100948774286038799349235726) (lf 7231862345302922264590) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1103514964915290292) (lf 9002947964452679057476) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 105561438314560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 8265006131814288850990) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 9076536757075279380502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326223))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 810731504132325400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 963886874261880910) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 1044943976207532068) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 878307490654584856) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 7084369466302363254814) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143173) (lf 7674728314962298044424) (lf 15638143173) (lf 15638143173)) (node (lf 8389501005) (lf 8781478938181588418608) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 954857684640227372) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 783720901484331052) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718215763) (lf 1062977064938602510) (lf 7718215763) (lf 7718215763)) (node (lf 7852466233) (lf 9002983999846767853648) (lf 7852466233) (lf 7852466233))) (node (node (lf 1677893641) (lf 123151745400899) (lf 1677893641) (lf 1677893641)) (node (lf 31339772715033) (lf 1008901982364893230) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272279) (lf 8707691947592964833302) (lf 15101272279) (lf 15101272279)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 8265060162915189489688) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728433) (lf 1108015258960576620) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925315) (lf 9076770951952484466724) (lf 1925315) (lf 1925315))) (node (node (lf 13758472325) (lf 89620801191966) (lf 13758472325) (lf 13758472325)) (node (lf 61026049777679) (lf 918821193724297246) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9076861008551869251592) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 1071984266475061296) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235077) (lf 95665833664558) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 864785694777147436) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 7674593213570546450452) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577847519) (lf 1108015266275442796) (lf 16577847519) (lf 16577847519))) (node (node (lf 119307280490633) (lf 6346391613663047041048) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 954862082686828596) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1153040261929697302) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424565))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061833) (lf 864777994169024542) (lf 31339370061833) (lf 31339370061833)) (node (lf 55531042086981) (lf 6493992579054663139336) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 1044931881713664038) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105864873598982) (lf 107212987547678) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458746023) (lf 954858784151683112) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 7231952416195958210572) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 8707800052675719594040) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546408279848181766) (lf 1008906378532118582) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424645268) (lf 7527082325669036064814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 8781587009179482718228) (lf 48934106488855) (lf 48934106488855)) (lf 3547567)) (node (node (lf 14765490316) (lf 918817891967893528) (lf 14765490316) (lf 14765490316)) (node (lf 1007667) (lf 7896125297933001785398) (lf 1007667) (lf 1007667)) (node (lf 15101305037) (lf 8781397866791225835556) (lf 15101305037) (lf 15101305037)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 783709903281045528) (lf 319523) (lf 319523)) (node (lf 1548469) (lf 954868682440998976) (lf 1548469) (lf 1548469)) (node (lf 6510321745) (lf 9002839860469435924516) (lf 6510321745) (lf 6510321745))) (node (node (lf 1122439) (lf 878288798956634136) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 783713201815928862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15503777927) (lf 7969786148149640167432) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 1099005863568244774) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489046913160) (lf 116559171977256) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 11879702701) (lf 963886874261880872) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1044925283033186318) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 9076861041537218084932) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551489900678) (lf 963882476215304259) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 7896125293534955274286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 8707610882799672016918) (lf 48934106603545) (lf 48934106603545)) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 7822239225953552613400) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819226783) (lf 117656066375758) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 9076689887159191650340) (lf 843811) (lf 843811))) (node (node (lf 909820592747806859) (lf 89620398850072) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304812884133) (lf 8264961087021922041886) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638077577) (lf 7969930263337716285448) (lf 15638077577) (lf 15638077577)) (node (lf 68726792233005) (lf 7674737344151785357360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182836929063844724740) (lf 1008900880973979692) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 7822230229749414133804) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 9003074035555431710734) (lf 14430134419) (lf 14430134419)) (node (lf 206716105588792) (lf 140753059315792) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 48929945329673) (lf 1008922875703066708) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 819754096549871668) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493337) (lf 7674737329858134196246) (lf 123709622493337) (lf 123709622493337)) (lf 3457321))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1008889885857792024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231151792) (lf 6493893499862860808200) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 1099005863434027044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988677) (lf 878296495940796446) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 86869740732446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 7674512144379207122956) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 9003074054247129382960) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295670933) (lf 918833285130903604) (lf 14295670933) (lf 14295670933)) (node (lf 103916265447573) (lf 918828890305691692) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 7674638249566820237332) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753462083774) (lf 140753999036534) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 972861642219094152) (lf 7084261376612771282968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717040857240) (lf 7896161325630509187124) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827027) (lf 9003074039953478221846) (lf 1827027) (lf 1827027)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 3154468875) (lf 963857187447570462) (lf 3154468875) (lf 3154468875)) (node (lf 11953940565910645915652) (lf 1044925282630533128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 7305739406784581795878) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 1008895937332641822) (lf 11745222791) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 954862082686615592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 7969930265536739541004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 9002983986652628320312) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301511) (lf 918841539252813888) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 8264952088618760306734) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 9003074038853966594068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3227913)) (node (node (lf 34636696838159) (lf 1008889885857480728) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548459) (lf 1008906378532208694) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 7305703376888051138596) (lf 1810637) (lf 1810637)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 783709906368053272) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 963882476215320652) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 7969876235535350530084) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1253513) (lf 878296495538143256) (lf 1253513) (lf 1253513)) (node (lf 97318390292645) (lf 6715425577628246376478) (lf 97318390292645) (lf 97318390292645)) (node (lf 13356277897) (lf 1153018270757289992) (lf 13356277897) (lf 13356277897)) (node (lf 7449976939) (lf 1153051258119880742) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 13087244328) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 117656066375720) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 9076536752677232869390) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 9002947965552190685254) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 112161125793868) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 963865983540903982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1044931880639922198) (lf 6510288981) (lf 6510288981)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 864774696573861912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592313) (lf 1008922873085821012) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 8781587017975575740452) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121270128132100) (lf 963853888912908312) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 7822284265248361283614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476048404616) (lf 9002947931467330224136) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 130307833233580) (lf 8781587024572645507120) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516071190675) (lf 107213927448620) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 7527091331768779194412) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 6789077440436839301140) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020088513050675347516) (lf 9076870055333542608976) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 48932092846089) (lf 116561319788628) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825639449) (lf 7896071253637961613364) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 8707800033984021921814) (lf 778333) (lf 778333)) (lf 3457325))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174565) (lf 954846692208443416) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 7674512142180183867400) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 9076861023945032040484) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750411) (lf 864780749256523806) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015240155303) (lf 8265105202209998159902) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 7305649320498383061004) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 1153052358302613552) (lf 7449747505) (lf 7449747505))) (node (node (lf 30238650343447) (lf 1008905283517022260) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025301) (lf 7896161321232462676012) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1153018271562596372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 9076897092324469669996) (lf 3162371) (lf 3162371))) (node (node (lf 253979) (lf 7895918115857467949080) (lf 253979) (lf 253979)) (node (lf 499763) (lf 1008905280899776564) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 6494001601647080685604) (lf 1810525) (lf 1810525)) (lf 3309881))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 6641602572536254922782) (lf 15772000427) (lf 15772000427)) (node (lf 13758931077) (lf 6494001586253917896712) (lf 13758931077) (lf 13758931077)) (node (lf 7449927719) (lf 8781478932684030279718) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722761) (lf 86869740642334) (lf 9597722761) (lf 9597722761)) (node (lf 1450033) (lf 918834384642424872) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 9003074034455920082956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566517) (lf 140753059119160) (lf 8389566517) (lf 8389566517))) (node (node (lf 118207768879239) (lf 954868679756505152) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669491) (lf 819750794927980590) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 6493992586751244533782) (lf 135804250415255) (lf 135804250415255)) (lf 3522827)) (node (node (lf 122056462221454) (lf 6715389545532692463640) (lf 122056462221454) (lf 122056462221454)) (node (lf 104466222563498) (lf 1008906380411404342) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510338079) (lf 8707655926492527198244) (lf 6510338079) (lf 6510338079)) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 6510092319) (lf 7895981166252251250712) (lf 6510092319) (lf 6510092319)) (node (lf 4094074925) (lf 918839885421969472) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 7231952429390097743908) (lf 1843423) (lf 1843423))) (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 7822194193255813709854) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 8707610875103090622472) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 8781587019075087368230) (lf 16577798375) (lf 16577798375))) (node (node (lf 14027202703) (lf 107214061027368) (lf 14027202703) (lf 14027202703)) (node (lf 3288719401) (lf 1008911876090232872) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556295) (lf 6125057700878335901710) (lf 61028197556295) (lf 61028197556295)) (node (lf 134706416615604) (lf 7674737355146901635140) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532423) (lf 1008911876090257472) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 864786791201767470) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1044925283570057238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 7822230218754297856024) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575607) (lf 8265105227498765598796) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 9076680879959936892964) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 80396297311661228071944203) (lf 864774695634100248) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915728511141) (lf 7896017198347805163550) (lf 103915728511141) (lf 103915728511141)) (node (lf 15637995657) (lf 8707691939896383438856) (lf 15637995657) (lf 15637995657)) (node (lf 15772246187) (lf 7969822198936891752496) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7822203208151649861676) (lf 12148170899) (lf 12148170899)) (node (lf 1843409) (lf 1153022669206519822) (lf 1843409) (lf 1843409)) (node (lf 7986913369) (lf 9003074066341757288518) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 117653516173379) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558569) (lf 954858786836348974) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509781) (lf 7674674279463350894614) (lf 123709622509781) (lf 123709622509781)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 918817892102406168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744817) (lf 1062963869524000848) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 8707836070477622345764) (lf 1892547) (lf 1892547))) (node (node (lf 13758472331) (lf 89620399226904) (lf 13758472331) (lf 13758472331)) (node (lf 26941189316623) (lf 7822338308443889827870) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 1071984263790706696) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 9002983982254581809200) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 1008901984982138926) (lf 12147957909) (lf 12147957909)) (node (lf 93091568007182266614972436) (lf 7822284272944942678060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400632900) (lf 7674584206371291693076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001695) (lf 1153055659521900632) (lf 17249001695) (lf 17249001695))) (node (node (lf 119307280507017) (lf 123153624596547) (lf 119307280507017) (lf 119307280507017)) (node (lf 94298575369917379513745432) (lf 7896125296833490157620) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 778315) (lf 8781623039076013375510) (lf 778315) (lf 778315)) (lf 3522863))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061861) (lf 783713199668396062) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 8707538817509052563464) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 7231916401692590342182) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448981879698046982) (lf 918841536971112478) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 96218744414351) (lf 963864884028997672) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 8781388846397831544844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 202317522141232) (lf 7674737348549831868472) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 84022336846697872777953286) (lf 864791194952532022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 1008900882853265452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 7674737328758622568468) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3416479)) (node (node (lf 12617678988) (lf 810731499300388888) (lf 12617678988) (lf 12617678988)) (node (lf 516139) (lf 864791192335286326) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 7969741127546529169444) (lf 8389369941) (lf 8389369941)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089473536049176) (lf 6715398552731947221016) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953559213) (lf 105561438404672) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 1044936279626022948) (lf 1826975) (lf 1826975))) (node (node (lf 1188972293469052934) (lf 3383707) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59926672416805) (lf 6641611579735509680158) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736550504384708614) (lf 7231916385199915925512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 8707836071577133973542) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027202697) (lf 112161125400616) (lf 14027202697) (lf 14027202697)) (node (lf 4362477613) (lf 1008918473160097832) (lf 4362477613) (lf 4362477613)) (node (lf 100949364581849158054887438) (lf 7305649321597894688782) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 134705476960436) (lf 9002983993249698086980) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7895918115861830975622) (lf 107215269625920) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 864786794288775214) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1153011674626949142) (lf 1777753) (lf 1777753)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 7084369463003828371480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 1008922871206674510) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 8707755005684329529380) (lf 827459) (lf 827459))) (node (node (lf 11476787339) (lf 918823944382414872) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 7527091324072197799966) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564237449) (lf 7969876220142187741192) (lf 14564237449) (lf 14564237449)) (node (lf 8389500973) (lf 9002839867066505691184) (lf 8389500973) (lf 8389500973))) (node (node (lf 945853788350218387) (lf 963864884029186092) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1071984264193359886) (lf 14430150867) (lf 14430150867)) (node (lf 206716105818200) (lf 1062977069367787600) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 3825410069) (lf 123158389325902) (lf 3825410069) (lf 3825410069)) (node (lf 3825655849) (lf 7084369478396991160372) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509721) (lf 8781478923887937257494) (lf 123709622509721) (lf 123709622509721)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 918817895189413912) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197695665) (lf 140753326931995) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 1153040262869221412) (lf 1925283) (lf 1925283))) (node (node (lf 1417357) (lf 107212987236382) (lf 1417357) (lf 1417357)) (node (lf 91276186993368266130636814) (lf 954849988058923038) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1053954476615417994) (lf 1153051256106614792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61030076637231) (lf 1099005864239333424) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117110136316053) (lf 864790095440904244) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 7822338316140471222316) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 8707610881700160389140) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577847487) (lf 140753327947884) (lf 16577847487) (lf 16577847487))) (node (node (lf 119309428007061) (lf 6420178589958019465240) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 963869282075787316) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 1062977065475473430) (lf 1827037) (lf 1827037)) (lf 3473717))) (node (node (node (lf 10134560903) (lf 3309943) (lf 10134560903) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 918821190502776862) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940565911115702338) (lf 6789140484234552836104) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676933) (lf 8707655927592038826022) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480971) (lf 954849988058832926) (lf 10671480971) (lf 10671480971)) (node (lf 131403384938639) (lf 1008901980485435432) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 7674674273965792755724) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679251) (lf 9002947957855609290808) (lf 7852679251) (lf 7852679251))) (node (node (lf 87421443301523) (lf 1008913531129298998) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 810743595673223214) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 9002947938064399990804) (lf 65426915254295) (lf 65426915254295)) (lf 3383707)) (node (node (lf 120958896734348) (lf 83568118530072) (lf 120958896734348) (lf 120958896734348)) (node (lf 94905178124558540946620442) (lf 8265060179407863906358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 1153012775078117412) (lf 1843421) (lf 1843421)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 7822203197156533583896) (lf 352291) (lf 352291)) (node (lf 1548461) (lf 8265105220901695832128) (lf 1548461) (lf 1548461)) (node (lf 6510288977) (lf 1153022670682914852) (lf 6510288977) (lf 6510288977))) (node (node (lf 10268778629) (lf 89620398538776) (lf 10268778629) (lf 10268778629)) (node (lf 90673421184014633310388236) (lf 7822203200455068467230) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575395639430) (lf 1044931879700398088) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 140753058971686) (lf 15503777959) (lf 15503777959))) (node (node (lf 114361021612172) (lf 123156241842216) (lf 114361021612172) (lf 114361021612172)) (node (lf 12953460911) (lf 1008922871206674472) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412365) (lf 8707601871202370748430) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 7969930297422576746566) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 1008918477656555596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 8265060175009817395246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 6789194535126662774806) (lf 6510288983) (lf 6510288983)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049378) (lf 8264961083723387158552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564847) (lf 123153624596558) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 7969930278730879074340) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 83568118751256) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 819742001921966110) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143113) (lf 1044949471886704648) (lf 15638143113) (lf 15638143113)) (node (lf 130307900154029) (lf 1153030368069730352) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981044251920580612) (lf 1008913530458210348) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 64324987412517) (lf 7896017206044386557996) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 9076861011850404134926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 206715971371064) (lf 9003074071839315427408) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 3825410057) (lf 1008922871206674499) (lf 3825410057) (lf 3825410057)) (node (lf 4362543157) (lf 7527136372163099492404) (lf 4362543157) (lf 4362543157)) (node (lf 14564368537) (lf 8707754997987748134934) (lf 14564368537) (lf 14564368537)) (lf 3375405))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 83571205849112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231119024) (lf 6789041405042750504968) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 1108013062688784420) (lf 1876069) (lf 1876069))) (node (node (lf 13758472325) (lf 783715955963707422) (lf 13758472325) (lf 13758472325)) (node (lf 91277957943850287122137102) (lf 7896161313535881281566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 6125057699778824273932) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 9076861030542101807152) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136283269) (lf 954862082686738484) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859493557) (lf 963864884029276204) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771093) (lf 7969786154746709934100) (lf 134704738771093) (lf 134704738771093)) (node (lf 135255903944894) (lf 9003083094431732973676) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 972878684850667668) (lf 7526983234382605828120) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565532897432) (lf 8265096207105371308084) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827019) (lf 9076861016248450646038) (lf 1827019) (lf 1827019)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 7181033515) (lf 1008893184392364062) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115943859833552900) (lf 8707601867903835865096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 7674674288259443916838) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 1008893184392585246) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 1008905279020367912) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 8707836057283482812428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1108019665060905138) (lf 1062977067757174840) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100615985504407) (lf 105564055650368) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 810743598760230958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 9076861015148939018260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681)) (node (node (lf 86441664369572064459407374) (lf 83571205537816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 100063880265782) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 7674638258362913259556) (lf 1826911) (lf 1826911)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 6715425574329711493144) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 112158508171340) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441489) (lf 1044942876695887908) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1138699) (lf 783715955561054232) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 7084360459103108497438) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335815) (lf 7305739390291907379208) (lf 14564335815) (lf 14564335815)) (node (lf 16040960235) (lf 1153052357631524902) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 810742495423397932) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 123153624596520) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791076940) (lf 1153011674090078222) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16577781975) (lf 9076734941847163109446) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 112158508154947) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 1008901980485697582) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 8707655918795945803798) (lf 53332287332377) (lf 53332287332377)) (lf 3211553))) (node (node (node (lf 4630683653) (lf 3178841) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 7822284261949826400280) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362543153) (lf 1008923972597448790) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 9002947946860493013028) (lf 1876163) (lf 1876163))) (node (node (lf 1155211) (lf 963877532842246168) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 7896071241543333707806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044953874094915720) (lf 1153035862943596552) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1067481769849749676) (lf 9002947953457562779696) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108257235091) (lf 864786796906020910) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 7822239236948668891180) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 7674521155976508391444) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675216444) (lf 1062977069904658520) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84122774184073) (lf 1008923970718318659) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 8265006135112823734324) (lf 35737953443865) (lf 35737953443865)) (node (lf 761939) (lf 8781587010278994346006) (lf 761939) (lf 761939)) (lf 3506477))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 8265105198911463276568) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 7969660047360073564168) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1153051257985663012) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794827) (lf 864777994370547742) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318524477583) (lf 963857189998084126) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 7674584201973245181964) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315529777) (lf 1153055656837546032) (lf 7315529777) (lf 7315529777))) (node (node (lf 47830836387863) (lf 1008905279020490804) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 8265096202707324796972) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 7674674278363839266836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3195139) (lf 1153055660864077932) (lf 3195139) (lf 3195139))) (node (node (lf 221203) (lf 8264852997332330070040) (lf 221203) (lf 221203)) (node (lf 499755) (lf 7527136373262611120182) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 6789149506826970382372) (lf 6510321749) (lf 6510321749)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 6715389548831227346974) (lf 11745452171) (lf 11745452171)) (node (lf 15369674949) (lf 6789149491433807593480) (lf 15369674949) (lf 15369674949)) (node (lf 7986798663) (lf 1153022670817132582) (lf 7986798663) (lf 7986798663))) (node (node (lf 11879440525) (lf 107212987924510) (lf 11879440525) (lf 11879440525)) (node (lf 26941189365801) (lf 954863182198259752) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523139655) (lf 9076861010750892507148) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852433461) (lf 9003074058645175894072) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782161559) (lf 954870336271843392) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 7822239238048180518958) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 6789140491931134230550) (lf 135804116164759) (lf 135804116164759)) (lf 3178765)) (node (node (lf 122058542669974) (lf 7084324427007554584600) (lf 122058542669974) (lf 122058542669974)) (node (lf 1548349) (lf 918839882334961728) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 8781442902787499622436) (lf 6376054863) (lf 6376054863)) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 6510092313) (lf 8264916047727113371672) (lf 6510092313) (lf 6510092313)) (node (lf 8389107765) (lf 954868679756595264) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 7305739405685070168100) (lf 15101321375) (lf 15101321375))) (node (node (lf 1188963496369373188) (lf 3473789) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055131685) (lf 7895981169550786134046) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504854511682) (lf 8781397851398063046664) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 9076734924254977064998) (lf 15638257863) (lf 15638257863))) (node (node (lf 11879424137) (lf 98966985670696) (lf 11879424137) (lf 11879424137)) (node (lf 4362477615) (lf 105561438289960) (lf 4362477615) (lf 4362477615)) (node (lf 61029271330887) (lf 6493992582353198022670) (lf 61029271330887) (lf 61029271330887)) (node (lf 134706416484532) (lf 9002902928456405270596) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118209782210711) (lf 1008913531800387648) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7822284274044454305838) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 8707601875600417259542) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 7896017195049270280216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 963882478765523020) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214430691536) (lf 7674737337554715590692) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9597722763) (lf 864780748853870616) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 8264952079822667284510) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335813) (lf 8781478916191355863048) (lf 14564335813) (lf 14564335813)) (node (lf 1941613) (lf 1044936280431329328) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 918828892922937388) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 7895990184446622285868) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 8781587005880947834894) (lf 1728595) (lf 1728595)) (node (lf 7986913337) (lf 9076861042636729712710) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 117660831105102) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 8265105211006091182126) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384981) (lf 7969822184643240591382) (lf 14564384981) (lf 14564384981)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 7822338305145354944536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557171377) (lf 1099008059705819244) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892515) (lf 8781623046772594769956) (lf 1892515) (lf 1892515))) (node (node (lf 1155205) (lf 83571205759000) (lf 1155205) (lf 1155205)) (node (lf 61026184060967) (lf 7896125284738862252062) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302214667) (lf 140753058725896) (lf 5302214667) (lf 5302214667)) (node (lf 7449960495) (lf 1153040263674527792) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295441557) (lf 1008901980485607470) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025196665124454420) (lf 7896071249239915102252) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 1044925283435839508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248936159) (lf 1071986469256413292) (lf 17248936159) (lf 17248936159))) (node (node (lf 119309428007063) (lf 123158389555296) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719541) (lf 8265060178308352278580) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 9002983967960930648086) (lf 680011) (lf 680011)) (lf 3375413))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 26940786647049) (lf 810734797835272222) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 8781325793804024987656) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 7674638259462424887334) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593097067773902854) (lf 89620801503262) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384971431) (lf 1008900880973791272) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 9076536751577721241612) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317387923504) (lf 8707755016679445807160) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 84023517438318590189256710) (lf 918834384642531382) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 6715425586424339398702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 7969930269934786052116) (lf 1761367) (lf 1761367)) (lf 3449251)) (node (node (lf 14765162636) (lf 819738698689347608) (lf 14765162636) (lf 14765162636)) (node (lf 516123) (lf 918834384776822838) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 1044926384021225508) (lf 8389369933) (lf 8389369933)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 158336117375000) (lf 7084333434206809341976) (lf 158336117375000) (lf 158336117375000)) (node (lf 1581245) (lf 7896161332227578953792) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 8707691955289546227748) (lf 1843297) (lf 1843297))) (node (node (lf 1188972293469052932) (lf 734173610880778264) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59926672416781) (lf 7084333437505344225310) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503909063) (lf 7305703361494888349704) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 9002983976757023670310) (lf 16040911015) (lf 16040911015))) (node (node (lf 96766553849992) (lf 112163272884264) (lf 96766553849992) (lf 96766553849992)) (node (lf 4362477609) (lf 112158508154920) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 7674584203072756809742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 140753059217476) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900690) (lf 112163272900684) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 918829986730311726) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 6494001593950499291158) (lf 53332287348821) (lf 53332287348821)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 7527091320773662916632) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 116556554731598) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 8781541981979301953572) (lf 827427) (lf 827427))) (node (node (lf 13624270987) (lf 918817891968114712) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 819741998834958366) (lf 130304007577741) (lf 130304007577741)) (node (lf 15637979273) (lf 7674737322161552801800) (lf 15637979273) (lf 15637979273)) (node (lf 7315497005) (lf 1153022671488221232) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 1008900880973791267) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 7527082324569524437036) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 140753058775054) (lf 16309199059) (lf 16309199059)) (node (lf 206716105818168) (lf 1071984268622544976) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 5972893717) (lf 8322138179) (lf 5972893717) (lf 5972893717)) (node (lf 3825655833) (lf 7527091336166825705524) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 9002839852772854530070) (lf 14564384921) (lf 14564384921)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 954846689524039704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 869299194305118384) (lf 140753327054956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 1062977066414997540) (lf 1990851) (lf 1990851))) (node (node (lf 1679501) (lf 774708756708950046) (lf 1679501) (lf 1679501)) (node (lf 91277957943850287122169894) (lf 963857187447881758) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 1153052355618258952) (lf 1679437) (lf 1679437)) (node (lf 61029808201775) (lf 1108013063494090800) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12147925125) (lf 864790088998453300) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 7896125292435443646508) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 8781397857995132813332) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753999085758) (lf 140753462165614) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 119309428007049) (lf 6641539518842936737816) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532897460) (lf 1008905279020580916) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 1099005862494502934) (lf 1810643) (lf 1810643)) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 86866653413406) (lf 1400875) (lf 1400875)) (node (lf 11953868503918561476612) (lf 7674584199774221926408) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676901) (lf 8781442903887011250214) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 954870333990141982) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 95665833492520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 8707691942095406694412) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 1153035866164822072) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 100063880175670) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 7822230230848925761582) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1062977065341255700) (lf 65426780905495) (lf 65426780905495)) (lf 3178761)) (node (node (lf 1302559) (lf 954846689523728408) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 918834387863830582) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 6789194542823244169252) (lf 14832804045) (lf 14832804045)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 7895990173451506008088) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 963875881695756352) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 7305793448880598712356) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1122437) (lf 774708756306296856) (lf 1122437) (lf 1122437)) (node (lf 90673421238059478307651596) (lf 8264925058224903012382) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564253893) (lf 8707655911099364409352) (lf 14564253893) (lf 14564253893)) (node (lf 15638249700) (lf 9003074048749571244070) (lf 15638249700) (lf 15638249700))) (node (node (lf 114361021612168) (lf 123158389325864) (lf 114361021612168) (lf 114361021612168)) (node (lf 12953460909) (lf 116556554731560) (lf 12953460909) (lf 12953460909)) (node (lf 5436465229) (lf 8781388847497343172622) (lf 5436465229) (lf 5436465229)) (node (lf 13798700558169410289718) (lf 1044949476047454278) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1253401) (lf 1008918473160097859) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 918829989817319470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 7674638250666331865110) (lf 53332287348761) (lf 53332287348761)) (lf 3440927))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 819738703387082776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564831) (lf 8265105231896812109908) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 1044949473765752868) (lf 1892581) (lf 1892581))) (node (node (lf 1206988890263601156) (lf 954846689523949592) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6936768500368374268044) (lf 7527136360068471586846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766020804) (lf 8707800026287440527368) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 130307497500845) (lf 1044949474571059248) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981059645284720644) (lf 94568939749420) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1153051256509267982) (lf 1744981) (lf 1744981)) (node (lf 1024123) (lf 9076861048134287851600) (lf 1024123) (lf 1024123))) (node (node (lf 5972893705) (lf 1008922877850550356) (lf 5972893705) (lf 5972893705)) (node (lf 31339638497305) (lf 864790089736650804) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272217) (lf 7969930271034297679894) (lf 15101272217) (lf 15101272217)) (lf 3391789))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 7896161310237346398232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620096901296) (lf 6493920521460625080328) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852630117) (lf 140753058955300) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758734477) (lf 810737553727979550) (lf 13758734477) (lf 13758734477)) (node (lf 97318524510375) (lf 8265096195010743402526) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132727140421) (lf 6789140486433576091660) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449976913) (lf 1153051258790969392) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822230218758660702340) (lf 954870335466537012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1008900880974069804) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 8707655917696434176020) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248821441) (lf 9076870070726705397868) (lf 17248821441) (lf 17248821441))) (node (node (lf 972878684850667656) (lf 711652309242986520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532881048) (lf 954862085371232308) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728715) (lf 1153051257046138902) (lf 1728715) (lf 1728715)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 86869740421150) (lf 11745468587) (lf 11745468587)) (node (lf 14295867589) (lf 8781388844198808289288) (lf 14295867589) (lf 14295867589)) (node (lf 1892455) (lf 1044936279760240678) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 1008913529518686238) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 98964368425000) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 1062977064804384780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 1071984267011932216) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 105558351306816) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957927) (lf 7084369475098456277038) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1153055654958497812) (lf 119311441748119) (lf 119311441748119)) (lf 3293449)) (node (node (lf 105014031999119) (lf 6420241640352802766872) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 8265096208204882935862) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 7969786163542802956324) (lf 6510338135) (lf 6510338135)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 7084360455804573614104) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 7896161338824648720460) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 8707745998485074772004) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1006739467) (lf 810737553325326360) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 7527082316872943042590) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638077639) (lf 7674674271766769500168) (lf 15638077639) (lf 15638077639)) (node (lf 15906726091) (lf 7231952435987167510576) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422740499) (lf 819749694678155308) (lf 3422740499) (lf 3422740499)) (node (lf 3691405331) (lf 6641611587432091074604) (lf 3691405331) (lf 3691405331)) (node (lf 15101206733) (lf 7674593210272011567118) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 8707836089169320017990) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 112163273277516) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558581) (lf 95665833754670) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 8781442895090918227990) (lf 5973385241) (lf 5973385241)) (lf 3244321))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 25841275035655) (lf 7896071238244798824472) (lf 25841275035655) (lf 25841275035655)) (node (lf 11806208975238779568176) (lf 1098953083653939208) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 9076734923155465437220) (lf 1876131) (lf 1876131))) (node (node (lf 11610988683) (lf 1008895936929988632) (lf 11610988683) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 8265006123018195828766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874766020744) (lf 8707836055084459556872) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 130307833036972) (lf 9076734929752535203888) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12147925139) (lf 864786790463569966) (lf 12147925139) (lf 12147925139)) (node (lf 93089501971846011145191444) (lf 8264961094718503436332) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 8707538824106122330132) (lf 64327403610181) (lf 64327403610181)) (node (lf 14020088513050138345532) (lf 9003074076237361938520) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101715094462613) (lf 1008923977362178134) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543145) (lf 864790092823658548) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 1153035863883120662) (lf 761931) (lf 761931)) (lf 3359023))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061863) (lf 963853891463200792) (lf 31339370061863) (lf 31339370061863)) (node (lf 680003) (lf 8707529810309797806088) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1153052357497307172) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863536651) (lf 878307491057238046) (lf 43433863536651) (lf 43433863536651)) (node (lf 131403519221927) (lf 1008893186271871006) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 7969732107153134878732) (lf 59928551661581) (lf 59928551661581)) (node (lf 202317522370640) (lf 1153056756349190192) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 47832447000599) (lf 1008913530995081268) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 954857687324721196) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 7969822183543728963604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 1153056760375722092) (lf 3219847) (lf 3219847))) (node (node (lf 221195) (lf 711652312329994264) (lf 221195) (lf 221195)) (node (lf 499739) (lf 864791189248278582) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 7231871364596804927524) (lf 6510321741) (lf 6510321741)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 7084324430306089467934) (lf 15772016811) (lf 15772016811)) (node (lf 14295801989) (lf 7674593206973476683784) (lf 14295801989) (lf 14295801989)) (node (lf 7986798631) (lf 7674737338654227218470) (lf 7986798631) (lf 7986798631))) (node (node (lf 14026924173) (lf 94568939094056) (lf 14026924173) (lf 14026924173)) (node (lf 35737416622125) (lf 1008906378532012072) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806791) (lf 6051198666989325418510) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329300565) (lf 9076861034940148318264) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 100615985488019) (lf 963875879145463872) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 8264961095818015064110) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 7305649325995941199894) (lf 135804116066455) (lf 135804116066455)) (lf 3195149)) (node (node (lf 122058542669966) (lf 7527046284777389129752) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362575925) (lf 7822338327135587500096) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 9002803831672416895012) (lf 6376054815) (lf 6376054815)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p31096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c6c0856b091a19e487ac7431c7543ce22d87230e86159c71d8679091943c622d82130d02091c246836d21df159c39150719b0215ac0d39071091943b6340821308b61dc43bc877710fa1f94425885b10161ebc24682450ace0b0c87650cd9c4e38d402f8e3f21ce200443d876f219943b639186490dd21b5431a869b1c7543ae28490e99c761d0c72050e788b619f42b4848ca1cb0b7c80250e3886e438630681fca1bf0db41ea429d85560a741fd50dd9f82200a86dc2cb1c7543663f2880aa1af003c00d855506b6055a86ac44d1c81434e42587aea1a3065c0e781c91c6a35142b5811d218542ee2ea84f08aef15dc2ec40098a1238ea003c0791bc601ec713868100e6343c0018001000e002416290bb048a07bc3d887e5101612342b38569031e433e1c38e3ea19b06dc04650cb858e0912864c6490e05162622c865d0a7e11ca2c3c5870ba61622863c6ef0ce2194a862c033005e3372861c45b091a059c1b58806a18319f42b7848c8733212c3bb4397872e0fd41cc50bf8e060c9c38350bd88563e9285dc213058a091407287ad217321ac3c350b78026003c0c550b5801e0632859c21304c60914858d05b01150dae42f879286cf0dac1f88366a15f17a4856c6030c3d20ce03e8832a15717c42af50a98a3e1c32853d0a5177e102459650a588060ffc2008b38832717342188750831f064c00d818ea1470ec484f50a18432012c119509f87860efc50f470d8bd216c430f47078e1a18ec38346c3804203147c146bf8d8618e435f509d8a3e17ac27d509b852e426644387bb90ce1eea84bc6fb0dfa304a84ac27105a5220644088830f81424e37786710e0942461f7908f8c0e07fa83cd079211542361c0837b07f5095e217843304ad422e302861ea11310b41c8508782460632842c12302ad420e30681fea1031bbc384503b863a0fb481d887e9f373e6c2ec507f828241da83ec69304ad41ee3ab8624a0f311842f485eb09053f5621584528c4f3f540fe46258c4e173431247e387da1fcc3f147d790ea1f5a83bc5f103d141d6303861ea0e7087413c802aa0e34134046505180be4142837c0ab099941b61b88246a0d7109c227506985861b52833c68120c5419634786d4a0c7116c245506186460fea82fc21b0d1e194a82ec24720b73dec3b75059825615dc29a50578d1e01bc12947a38f46415643e8770a0a7410c8258088904340ac410505188b6122c827c089209b2004825c87b0edd412613b82eea08f1514822c885105721d44154f758e6e3dd2821c45b04261ea440082470e2a1232820c66b207f1ae47b586baa07b1a0c34b503b911a1f7281cc2111f6a08b281bc5b10eb140d620d843e90e7221439887678ece21ca819c4030e751d96440876510e21cd2818c305047a39aa817c5e10e7140b622c8470890f116c243502b90f62002114c21104511cee39b873a9a7706ac0cf81b51a751ce639b8738a0531cdc203873aa04f0f343ac50258daa09dc1fd5023853e0fea810c43703f9407e26285df09c5407630684370ea53df62178f7ca03718243908750a0331024359873ea02b181480a50178bce1aac7ba50158eae404e2158752a023136c05c44578432011433983590471115622b83ef08a91d7e006875f0eb9403e35084cc892b01ec24a4fa786223e9a24ac4630afe1a4424a50038afe400a806c4350ea9402e41f8774a013086c1c18254a00f15542dc500584361a241295003871e3faa800c6650d2d3ffe3778ffd870e1c8a7fdc32307253fe602881569fef00840c64ff5824606427f9c277056d3fc643e878c9fdf212c3fe4fed90fa1e8a7f5c6ef0e450b6e09283fa85af0b6c16b83fa907f217c41f4fe98d1a1a541784fe78bf618045ab4fe59f8a21fa7f1c2570d1e1a4c3aa4fe18d2609527efc12903153f76091818a9ed317b47b44fdb882a3d9a40bc817111a21327ecc151028200aa7b3c5f11ecd3f5e2f7855c9fab04a41fd4fd38d223f4623184949f9f118c34a84949f9b086c34a82569f97103c2294fc98bd6147c2794fc78ff21e0643587809f8b223440b478f90be1e3a7e1c6ef0e051f462f584f28ed71dac3e84fc190fa1fda419c69504a9207644688328ed31da440e47b791061eda7dfcf71109d3ef6419888d10fd20ee42b883a9f771d9c41b4fb98be63ede20781ea9f6b1ff442587a69ed717cc7b54fb38df6101c39e4fb1844637e27d7c69d0d753eb63e5887511093eae13b82f09f532204356876510c61b9a432c76910c93e9e206844e9f4b0f347b74fa381aa07aa7d0c21d043e0fea7cfc27705791db63b687d306e93e767c3843e9f3704ac0fe47c991061f227ccc46508ce17627cbc5910a5215227cac5290ae93e4e7b986e69f23100c20e830d0d5a3e227c7c6ad052d3e361918f8b84ee10441fd4f898e6e0ed437d843f0e763e1e7b887e88b7f1cdc20486ad0dc62184431876d0eca205c440873f0b7616fa7c2c413028a07a27c1c1eb03ce104c0ab4f8185a60fa41ba4f7f863a0dd27bec17503f93dee43d87a88fe31dac3f847c58ed61f127bcc2d310c21efe44687be9eef048c0154f758dc61cfc7b9c8631ee3220c4404795911a1e522dfc5bf0a1d3dbe205844e9edb104415c4f6b81ae3da620a81ea9ecf051c0f44f658c9219040fe817702ea1c8a7b1c3070d961b927b0c4c909e1) (ReplayFast.packedGroup 6 0x19f422d90c10ade202438b884b10d90a7e0cb844d06320f5c156829f06460fec1bf910e8e2343ec1098e3b1c7e19f402f8711010e1de43bb87e51096202c3d790670d9a0922374d0370e05027633190428107020c343809d1c6a1ba487e8e3e8dd3126470c80351c6a1ba46f1805d04c6382483887f710fa1dc4384c1b7010d1ba6343821b04aa38d41c2838f1c1236040dd805b220a199c3328e191c7a1a6e01a848b8b124154043409d8942020e713805f1c72122c70486e91bc609846fa809d0c8618dc34186851c761a6c3848197010644448779115836e38d2888c197222543be71c86831c761a04109845b06da43bc401880910fa212c3fb87af04920b2c68784ab1c3211c426f80fd19b943be34186850c821914321868108b612342b384ab1c3238ec8338e3f218236041b68e410d02084c22d906f0ffa212c3d786cb049141be87984710b62186430d84cf09be41642ec906f19b91c2671f86810426017c22d87111c6a439c401880110fa21ec42d876f0c6a021c3758035006238f470c8d450ab20d6c38447119c7e1a04109805f08b643ec04387710ef221f43f2885b10161c4204ec6e91bc609846fa809d1c6a06dc02f91150dd2378c340911700be444422d87790fca202c0b090ef0919445e0db836d00be00146c08387222b38fc873880110f61dbc888c087006a38643338696800b017c22d856b091a2004403887b10be1dbc3c98004813b38e404e81972222444e86a83d4a22338e404e819721f61ba46f186810426017c22d836d222238fc34b863d0c7e18e433386651c3238f437591130ffa212c42e87af0c6a092434d9116a22738fc71e86eb06da378c340821308b638e4238847309be150c66e8d45222a18d442d887d0f56444c1249117a0d238ea88ace390d3638ec72080490e9211341eb832306a60e6c1fd8123015200aa388c6350e221232889c68104261eac12482cb01fa343a888c387221f067c6c0409da1f61ba46f1868100be116c04387710ef21ddc3b7877310fa1f94425887b10d6216c3fb875d10161ebc3c8879f20ce12342b3809d02c21c8c71f90c11b02071c1ea818f21e610e40f7860f0419058631d8696813b084c1b68249058602746c083871c7e1a5c31c86650daa38f471d86eb0d3618d204ec567013a04740b08d45039a43cc307820a8dd3017c22d821b0d12402412a8d8106da0e1471f90c10ade2004403887b10be1dbc3c986e91c6a069c002c087000a05a2374c05f21f6067c043448b9c4e017c22d826304d6378c6fa821b0d12094c872910f05ba0b0c71d8d0f0cf2122c400880510f621ac3b7878701d2000c0da8086878b38dc1e286e9221b1a1c836c6630d2d19fe33f906c811f1a7435e408d886a0fea000c08d0002023a884c38504a943d634e86d4a1db159c2b58d811feb06fc7fa46e99c6e0f1471386630c62378c37490fb219a410e34286968dd31a04109805f21da0914161845b011241443b887790ede21f43f2887b10b6202c8218e3f0d0a43c432486e90c6a1b3488450ed80be116c3d887a90fca21ec405876f091a02340448599219343ec71a47dba1921ae2318c663220915fe391838f1b010f1671b8e39078a128471a87db1bc601742bf8e0921da1dc443e87f70c62126470c8459006a11cc23885890a8241c429b84df1c7a351471f8cdd06b60dcc0248d81037e4212838c45920e143b6044803509323862318c05d04261dc43bb887d10961fdc3d782470c6219fc71f84991c3241c601a84730b1215048388e3d06b635122bfc4a11c6a01740dd808d0ee221f43fb877710961ebc02e87291c8238fc87a836d06de43b42bf8d80a1eb084c123867b21e91f6e2508e350d0e086c3ed8e0904aa0e1471f868721fb1c9488650ed8d0e1c8c24c86ef1c32420471e5055a0aa1fda840c0350b1141c601a84730b1214dc71e866521011f6e2508e350e56442c71e43c59c7238dc713845b00be41c487d80890ef21ddc3f2884b10161ebc876836d2202378c1e28e09070a0e0c71f90c11b010f1671b805f21f602243bc87e51016116c87e8d81218238fc1e2867921d10f1602f8e3721f6022487e8d81034a1ddc42587af21da0db48808de30fb61dc443e87f7078a4142879c5b90a6e43ca1e2ce370d12086c1b6845b04a6443c6fa90010789443e87282dd1c76142468743c59c7a10f41e286fd21e711cc87950fd80be43ec044877710961ebc876836d2202378c34490fd1c7e1c9c886d0011c79442e3329104a2131b5471d51058d121a5a880c2130d02091a876c05f21f602243bc87e51016116c8828d81218238fc88090eca20b1dc443e885b0ede21ec88251078d124022876d0ed1bc544168828e3f0cfa410c8808de2a20b116c34290fd0af6378c39182130d021ba431a869b21d1440e29b855308e6386204ec165001a07bc04e80dd01f2343a880c68921ff086c12a50fd8d12086c1c78254a1f700d487950f9886e18343a850f38956386282ec213034a0dbc82e808ca0e3389c02f8e391c6a43cc70490711bc6086c344900904aa36041c281a71c7e023482690e6a0e338d4713805f08b61a0486690f920e143b634290eca1f343cc70483870d0a017c0db90ed011943de1628244a1e7017c22d81bb0e521cac0468e411c7e38f43bc87770d0a1bbc3f2884b10161ebc8788de321e6)) (q (ReplayFast.packedGroup 6 0x18cc6f18263071a36040398e270d0231bc22d805700021de43bb87e51096202c3d7848d2202159c1b6818f0e9710dc841438d8ad60e32319ce2718de18ac34484ec8c57382402b863300f201cc6f18d0f21f606d4340826308b642cc04582c305961de43bb8e3b0fca212c341880b0f5e123431591010ace38fc1b686d50c921c8a319d0fb1c12015c6c0874b0c66378a3a5c1a50f9918ce7048d81034a43ec22d805700ea343c04387790fca202c860855782ce43a471f408f8cc6023a1b8c7092205059e33c850920c503763b7887b0f221de43f2880b0ee221f43ae845b091a059c244863301ba0032004ce2700ae002403c80731bc6382463782631a1e0dc471a85571c7e065c00087790fca202c875906686e31a041318213032e43ec859808b05860b2c3bc87771c761f9442583710d06202c3d78e3f21e2196632486d4871b116c32c40099c4e075c02b8e0918de36043a58de300ea343c344819708b6007487d84ab0b6a021c70c87710ef21dbc43e87e510f61fdc40587850f22430471f8feb03e20e341358df5001201d4687868900ae0db412581650016039c28490c8871b360402b8c6f0e96378c03a8d0f03e2116c0cb90fb010e1de43f2880b218238fc3b7887b0f0a1dc443e87f70d1200748008e3d0cba11cc08b838d0013094416182df001203aa1c6c075071a07e437e814514cd3fae6a28cdd1c7a19742a1847299bb19947e1465984c619623e6c2630116416c08f44718cce199470c84711c791d2e131868120b9196634090fd023f0dbc8804083810631bc71b84a5023d159610d88328ac315842e785648aaf01a432c4345887a0c2c51f8fa71409047e713808318de38dc829811f0aae36048838de3096a12bc71a8e190d0201a40cb845b012e06bc6a28123068a1234401887d0fee1d2c66e803b0b1238f41ad83d702ae1ece2f88fb68e9701a408380fb1bea343c162874d07aa443c0c54557896a068c71a43458ace15a48678190823f38dc0418c6f1c4e414c2578e19096a38d404d8feb19ba00ec08f91071bc61a041a28df5020243bc71d86830d2e18e43328e3d0b1241a43a54345a20e378c340806919ba00ec22d834507a60f5420581e506b643b471e848d21ba16221a2c069070e1d3471f82c721ce38ec401887d0fee162471e826d8cca40f208fce37010631bc7139053095e38647f58cdd0076025c04d84b51c6a116c6c080670ad6047c340848d1006201c43e885f0fee1e343c985891c7a09b46a2835b07a60f5c1b681690236055c2ab8fb684db00ec08e85410269047e7138e351b0215ac0338e3701060e7422d8de304361a2412a836d070a38fc2c390c113e2201c136872510be1ecc71e879310ce05a43e6811f023a0d146a2835b144d3fae7139053013612bc70c84b51c6a041c07d8df51a1e01948868de30d020b143c38d810e961d341e983d5065a3fac6a281231fba443e0c890d98c16430e21481fe9fd7019422d803d0a82162471e8feb091a200c43e878d026d3fae2b385691c7e1a147f5474d8d02084c1b68387049238fc3d890d921cd1d2e34082131a1e019422d87fd0fea212c43d87af10020924833848d21ce0db428485671c7e38ec0c7874d0e9607fa3c3c06508b615ac0f8848d21862014005886b0f0e0392886cd0f1c6a389c10d8689201209546c0838506fa15ac0f8858703f2276a87ec3c5091943be034810702023374687809f0a120b2c83190d581d2434e85c8804a0a7414c70450cd8be2079a864ce3b218b1a5c838c6390da905860b08722a0a712d471a87290e5638fc71e90238d0a4002436c42507220fc4227471790f61e42384c5530aaa1c2470c471186a60f5a374c35b07ad19fe1a9834d07f5196687383c50c57084c33f44ed8d2e199c25c44e985ba40121e2d0d310110abe27684e90bb10ab62a18e3c810738dc0418655055e408c71f83c50e22378c1308df504c6382402e86550c520204713862b20da190c32282ad04c237d41318e090caa12ac70c865d1c7a390422686e88c5738fc02e862b0c5238e432b86591c7a38642558e3521ce15a44048801109621ec436876f0e2e38fc02e836d06e644446c08087006235141ad81bf07a5408e32a90428e231954882437180ba0dc412387a910f61dbc000808903764322384c65d1c7918b602f90e6878b0f14886862c8d370e241c683fa8c5b18a4713805f0c5a195434b43c59c72196470c84990c52389c02f83c50c5b1a243428de31c7e433487d9052878b017c71c86591c32195c71e84ab1c6a15fc3bc87e51016439c71f86ef078915fe0db8000878b18b431487790eee1f94425880b0f5e123487885670ad615fc6f140839c6e020c1e24471834e016c34d429f834e19f400240838106198c14f82af8d0e1a5a14fc083013a38fc33180811c4e017c33e906d0c8a190434486831bc6098c1308e091bea0a7c156ce350972439c4048801109621ec3d7876f055a43541e783d5032e021c0168031218a3514277814d09050ab671a821306da092416190d506320abc8628708853f09846fa82631c1238fc14f82ad06e636040e39112855b4444388429f8956386487d82131c7e19f402f845b0cc60db4388829f058610b412487ab0f6221f43f287f7101611c486084cf1b021af41bc82ad20450a7e14f8e4090b721f442d8634a06f) (ReplayFast.packedGroup 6 0x377a7f0ce0509b6335a7e6c6dd1c1d3ece36d8e50911b22346a24fa78e5239527d1c6dd1c9d3e3e6fb86dd1c893e3605e802a9c83386434082c5111938fe0919087032238f6217908e9c771b747164e398bda104c0f54e378bda079a71ac50109fe345a446c80b0f220912441cdf904be379a43ec2df10f71a3c129487586da063a435c737202d219e033903690bf1a74820485d84363f8a42bc4091f1d01fe02e807e90ab1184863484b88b6430208fc069023d212621c90a2908f1cdc80c48458a2a407a421c5f31f451d0639b8740845b084411642278422089a115c211045511b622c846c88df1164237447588b211d20fac1db03e9092610982488487084c121448d88b61232122c21304891fce39b8fb28e7b1cdc39e448988b6122239fc7370e7d02963f980a48fb31fcc3ec47998fe61e623bdc8570ef520be42b8854902b215c41747e590ae20523b1c7e50ec51e2e3f2878a8f071f943c147798fca1de23b0c84b0ec1202642588089027219c40947cb90ea1f2a3adc8830eb50fb644183ec901f220c40747df911a1f7a3e9c88d0fa51e8642f87a0904721ac411479f90d61e7a3bfc87d0efd003643d800c8c6b217431a45cb908a172a420c8470b951f7e42085ca8ef721242e5475b9086172a1f6c7df07d902963bd80a4801b1d6c00647618ec200323b1c7630019389e32486ba9c331a040348e098a02418a0b3c06502cd37d62f690748b4b16948574de380d244026c0c46720b1351603490669a1f11948074c6f884e3e9a41bc07920110a0e10e828284a7086c129425184360942266c465099908ee10c823a8473086411c4235843208d211bc219046d093e10d824e89071184241432b843e0caa29ac4670a6908ce10c82328f1b01e43c6483380f2441a274c07509d120a6218901a900301f47e647fd87f20fdc1c947f78056191412947e182da00aa160c0ed00550aee15d83f305811e4e3c9885f0f111f362e583ed0f9a21223eec42d1f191f3642b87e084ab01bc10d90570d1e0b9c17582548e23112438847b1865a055a156c06f05591ea60fc81f113911e463f287b084ab09541bbc37707f51e3610d838f1fc1095e10d825703f11e1e161818f03de03aa3c2c38507a91dde10d83850d26094216bc21b04aa094c1bb82d68d8717cc361474d900221ec384c76f010d0ab610d82ac8d33213c319c883105118ae03e8fce88e7116423942478426091a2abc38307a9153e03c821b071e41f21c6c21b071913b610990ca88e3172c41b887510890e361c1883286e302ac2ec42e180ee3f42156c69322110a7e8258784853b04740ce8168834f153c2ec416583de0632041c87b0f09002e30286228013002c0b24007911a1f741f640059c6e020c002807118de01ec6c08687094238d42388696800b020c02b8e371c4e116c004800500da01bc0358d811bc6343c3408007034e12d471a856b091a201c42f879303e2068c0b5836d2225069e0378de300d6343c6fa82c50d0201b46c084b51c6a03760d18786800f07c486840059c6e020c637829f222a38dc041800918de03746f18e270d02069c00280071bea0a7c0398057003a003c00d80190356351486b8e3d222631bc87d86810426116c1b6837f070e0de471f86eb055a0f1c223815707f61544384837103d61ff414e884b10ba1ebc31a82490d320b0c14142ad9a1e1a0410983d706a60fec15682490f621f9440581671c761a0c16c86a30da90ab61618319053a0442003c0731a1e015c130807f0f5221ec3b7808921f6001c71a429f800a01cc68781a71c4e03746f1868118de002402b801f055a38d41708df5053e200443d876f1c6a31bc7138087006a38643338e41089a0f5481e90db0e990a7e71a8e2721ce0a7a170c0731a1e015c1308007216201fa156ce2721f6021c87d868108b61dc43bc877710fa1f9442587f710161ebc0b3848d1c76159c341807f1bea1a5c32a863b0c72199c33190f30daa386471c860505c241bc7fe875080ff084c13090f6800b31bc6c0819f01ba36046f1807f1c4e1a0471a800518dd04d620983d680ff31bc87d80dd00fe36040d38e271bc61a0422d8057001e006c04387710ef21ddc43e87e510961fdc3c6880b0f5e43042468e3f0ace0ab41308df5026a35141b885b90bda03f47c142ad80ae44040b180f11391069e0cb8e2718de002402b81a700e6071c0df8d0f1c6a351401880870ef21f9440590e70aad069e71380dd1bc631bc00480571b02069c6378e270d0238d40cb8005800a0dcc14fce3f0d0a13b20d3c19721f6069c04341618d0a05820d3c1cd1a8a36040cb845b0ee21de443e87e50f1a202c8608e3f026b1a1408e90fb026a1a5c3338665055a386206ecc6f0012015c03c8075071a01e46c086331c6a01d468780090d12389c02b801d0ad6069c31580dd0006351414f83d307aa09441a68353084e0b0c1fd82e71c761d7628490d502cd0a7e1b68385053e38fa319c0791b02067c00490fb00ea343c03c8d810d12389c02b801d0c57116c04387790fca202c86081671c7e38ec1c283d307aa0944205842705ce0fec1a683271a8a1c8c2b380dc871b343c6c0868918de389c1c684ec81bb00c408e80dd010d0e360cb868921f607346a2811d010e03742b3856f1c7e0e140b04009a0a63824713805718de00243158e350376))) (q (q (ReplayFast.packedGroup 6 0x4004730462f801a095c06e84b501d601bc34490ff04a610b4002850105ea0fcc227862f1c8e1b6c6fb462f8c5e37bc36d8e108c5f1ca40dc8e01087a026c51d40eb80de1a2412982c3000a21f483680eb0f1a337c106c501041a201485c80b91b121b5c6c3420d80ca059c244856b1b1103ae344906d00de21f40758e110dae383a075c0eb1c961cac8858e6081d71ca466f40dd800a095c0328501001a01bc06e8e0d1bf210f41068e550d261e341298d85201e0b0c0d080eb0f121e84104420d8e4e001206ec00d00de095c06e84ad000a0194280845b10fa38747288167100620144058fc1217218ba06ec0050a0203747218fa70c2a1a4c3c68253058638346fc843d0419037643e8e431f4e1a4c3c68253058639446c2867901b91c9e393885e99c301947008d7b0172434c4254cdf80de1a2412982c300ca140417d8ce502ce201485c80e9013e041c66f420d9b0a403c0d080b9041a1e843c4462f8136041c8648ce1006e00ec26d862e99cb37dc43e8e4699b7156424147918c821ae212bc2570f2130c6351882581520a0a12bc00d00e238ac344809b04ae209470342578d1201bc41982ad04ad209639590011c61095e6bf825703e2068c80f89da8173018405c47918f2238ac25a8e288f23128c2528e4280e300340378fce80c710a4229400d800a018c0068d070dba1b6c6898d1519aa345a031c00d00c6376c6f380050dba1b6c6f48cd51bd5018e002800d00c6026c41284b5095e30c40328e1910161e4434082c50a02201485c807119b303ac36e86db19b207c466a8d8699b307c46c44c319c32202c3c88805217214046fb8df10c2a3f1c26c8dfb186243c46bd4c318d02019403882c3059637f443ac68321e9209603180051c32202c3c8880521721a0403285010136209416280eb00e2403a412c00d1bf101c643a80ea80c7018c6f084a51bcd018e04d800d000a018c25a84a51c5237cc0388cd920f901c6006809b00c612d425280711be638a4257806d186206bc4128d42986300146188cd99c5e335471d4c31800a40646a38e171c52001480c8d430a82294c52785e90e1a174c2ae40719be638a400290191c0e3fac0dc843d13e641ec4f440639af2018c002800d0136163461890db096e01c486b86151bf2361480782c5034603ac3c487a1061e0832618ccd91c560014006809b00e218546fc8cdb031e0f5421481ff0c0e30c42cc8a5299b700141c38e550e4a217e7298fa310be3eca43ac1ef10ea092266cc005001a026c44186151c5601c48688cd9201235f40d1901a99b342bc6c24cd58cc640f2668c09d1bf502e60f880ea801b003405c87839a221df625a8d128173003468280050172343430a810719a2344c2578d0b09b63f1c71a903d0cca34643928d1d1a3502e62528d12801b001400684a50172378428084af1bbe12d46f28615020e3f8c66a809f00761df205cc00d095e12d400280b91c32200c3bf87831c36041c66f809f007640423c1c09b000a02e400684af020e185470c880b0f22201485c86810a02018c7e384cf0f06336426d84d919c6198c81e869719ca190416586bd04920c5c86f4cd980c6336404f84dd01d2387c1658663207a38823c1c7831c0a1cac3948e23204638923c1c4db09b23f8467187290cc6410c67340b980c6003425784a5096a00147148e170f06381c04d8093020e336c04f803b09b602e44128d7f20fa07c47178683207a195431c902d0daa1fd4161808301c920968438ff506fe420a3c1c72b0e5238c48118e32838b20946c5407180e2432a006c1c5001a43b46f3400d8f06003472141c5801a07148748d799c861e0e2518e2a838b0714721400d9af243740068de7000a163423484b700e2041c86580630f0500362c68d7921ba11a425b8071000a43ac8658de700c6084c083800ca1d716346bc90dd08d212dc0e190d09af3001428090eb013643b46bc90f18ad643be0d18a50a1db019400285011c32201485c81072193403c86450eb813643a66f3800500ca140422d82131c32201440590b9006d437670e90db893638aa7e3cd451042147271fc54108dd351e71f8a5297e3195481e40b999b600ec6a1854101723f1c237476388620fea073cacf02b62fc201bc06d020e338404f80e703de0634843811b1a8e00dc3b1507d8b1a00146bf81f120f936361f981ea904b36346c4478b86f206423c1cce1201e027c26d861501ce1e2c28e400d801a33823bec51d01721e0c412400d89b600ec04f8459001a1df405c50d79b0a403c86b468d8d1a3f4286bc1a302cb185480d400d81060034073811b02c939060318e40a1ab1d0c6fe4d1d8e8634726c6c7431b19434624a8fa6a19f17ac27850cb8a063f443468e50a193039c04f8ce0a18f37dc2b68e00a1830b1412250b387de0e6a857c1a113d9406e4e4901b13e5428e2ea86228f171e2c412507d9c5240640d18a532036275a4e8c1f113a141be0fc842f0866093a834c40f03d1419e6c185691b154176192812ca0b301bc3448256a0af0ca4096488391063832317c62f2059414e86980e6a09718340fd50418baa187a81bc06f10f9407e2b5856d1c651fe641187f8a037181c0fd50198c2a38a2717c5030a0238ba7d3cfa71c19405e26580b2a01f07c46c2500983e235f27fec4db20593fae6f08e0704be37ca7f1ccd509b6) (ReplayFast.packedGroup 6 0x268e3b88fc10353127c79b84a109b606a47a0475d80c2332c27490051a6a0b0c02c809f0eba3c9c38480870ede020c4d1470980c2332c6728061199620cc2508eff03763d0205dcf570e1202ec67e47dd89523c4a05dc061199602ec7a587dd1cb609741348e991dfe20cc672c19f1ba91f760308ccb0cd208e411b84110fba37546738e9904c6098477f8ed505363392673c0790f0d33963ee8dd5032e0d2c1fd8441111b0dfc1ea47dd80c2332c0d2819b1dfe0d5c6ba40bb80c2332c017888d1e4e1f7469a8059010e1dc43b7877f010602ec7a54ce1854a0d4411940bb80c2332c04f80590176396c12e8e9900fa401416189a381d2140c4d140bb80c2332c0178669046e0a1405d84991e26136c4d147dd80c2332c0178f4b0fba3b542748e9904ba01741318e5b010e3bfc334877104723f041ac8f5b093212847898cdf8b123d0266cc69504a522360308ccb0f363cdc3d28d351e961f740828ed48fbb0184665826104ce3a6472d80750f0d1e9601785508f3719e402f802f09fe1d3483147818f3a1542384c06119961e0472d825d1d32099c76a8f4b04d23bfc0198061199613a469a8059106637543448f57033e07c43d282c30f3643fc1b680090e111e964198dd500c2332c0cf84e9200a01f43d28f268fab20cc6ea84e90d123d5c16b807d1e4e1e743d2cd3500c2332c2a8c0590aa11e76030819f19951e6e7ab84e91a6a01f47938509106637541618167100a42e405c478180c2332c3c08e9904c23b547a582a701c91e067a587138cd244122a8c74d02cd0ac61a882b080c3154403044f580720a2c11444899056172a22bc673047101860308f4a871b17342c2416588223e7a030c4a500c1040e0b8812c81cb19a411b406180c21c4c79b40619e4e13d4789809b0126018472d80451e82122476a8513096e1e1c3348e99047208dc20880e51dfe097c7208d3501f633f414e81b909b627aa072c4f51e26018472d8f4108ae0d5c7ad8d750cba00f442f87f52056386469a80fb03c9018627a8f4b0966040c6ea8f41034605942448ed504b23a640378f4b0d1243fc1b6825305863cdc0308d3501f6026c1c640619e8218540d181f100121e6c105400980c2020c38b800901c9059604d81648aaf174c30f4165820637547a085571e6e068c0b24557820637541108f4109123b540848cfd05760a2c0d189e082cb3d040818dd509120e3407d8d3503e205921c6c5131e26088476a8cfd05760a7414584db13fd040e7898f4109123b543ea888d020633f407d81091a6a3cdc30a838d1dfe155c3ce87808aaf122476a87d5007e19847e08fed10be11cc1158d750a6e0cb43ee9084871b3cdc2ab8e99071a20cc25b455789123b5472085568f0310f40dc820e8207122476a87d5007e198414582290f4a1e9c3c08fef205a136c79b8103016e027c69a49a3893e3cda446c2211e82122476a8043008202546ba8cfd05760a2c0d789e090bf150423947dd837a070c77f83371ae91f5612c82651e963a644198efe85630ac411947b1882a0ae23c9c66104521e267da84728f0f1a243348783a1fe094c11c87dd046d1df633a82388e4f103422783f705791c4e2598f4a8aaf155c793462f889a3d7a27dc0450465122624485511e8112260808d35091237542ab8f2700ca01b408681071e6e33f430a8501013e13ec74c90371eae059c40290b901d20b0c8028f4a89f714047e384db09f5155e2528f4a891312240868f3689133d2c0808d3503e2041c67e809f09121294793448980c214042b590530911154625a8f4a89f73c4c27ac4af1e950dae0a2841306ab17cc0f44345807e11cc11585370f610b063b8876f1fda3dec1158229048a091c202833304e2107c1f687d506e90a7627a85d109f5095e3408069058e13fc44641a9807a38fa0d3c1230582421a038c2ed10f500de2a881a6801b00dc006800500e2343404d82571a02019c1aa8d110ad606a41568d1b1096201c1b5829d1c6a43ba14ec06f0d1e40dc12a90ff06da0a7467f81e1022906a601b80711a1a095c68083551a2215ac002800d013634240d483451c6a29421a2c9f11a1201bc347903704a6341c175834486ab00dc3be4257806e00343c1878d1a36344c41987291a1108361e5844e838b048c7fc40eb86460d8206ec27f0ca500de00680dd055a095c03280050a0201bc01b84b50d1220cc1299059058603ac8728ce1038a201483184890e26419c2b58e4a838b01bc3448253058620cc85c8cd881d70014280820d1c9605ac6c1403781ba00dc0e7800d055a001412b806f1caa0194280867d20c6201485c80eb20de05ac6c240eb87061e1c12740379c8600dc002800d01ba0ab472a80eb0e4a09547298e5706aa112404d83d681d73ecc6fc4037801a0374156800504ae140403780371c96393422680eb1b0641bc0b5c1f10ade2b3a075c1c30aad00de00680dd055a395412b8065000a140422d90e70ad2201440589a32172026c0838037219103760028257001a01bc06e84b50d12094c87f82c3085a0db4075862f0e1e1e3483787270d8a33547c785010f1201940dc81c503e215ac05c879302d51c9e16180050a020bd41f9844f041a382c6fb8d83087a07c455c420da0da0832317c00d04ae037425a80eb0d1200143178cd51f1e335439387899f9a37ba393c72b0e52)) (q (ReplayFast.packedGroup 6 0x8ac7a586610fb9037e6ba8f4b00c2332c0048e990f02396c12e80311a6a0164044876f20563dec3b88fc100123a640308ccb0f02396c12e839d0062084c69a80591892312c0b48f2708b61a0470c8d45048a3cdc06f875f023a12a416086611e2505a66728061199600c416b86550cce05a20cdc1f30f5d05a642f8f12801301846658d3500b2000c12b8ed51e96002477f82ab106609b46ea8f5b02d235d40cd855104ce197c19e80850f4608aa0b4cf4b00123bfc12b8ed500c2332c1758e5b04ce05a2175c04f044d05a67a580091dfe0aac0308ccb1a6a01640b481f30f4d05a60018f4b00123bfc1368f5b0cbe20cc6ea82ab00c2332c114819f0e12095c76a80030602278c1758f4b00123bfc4198dd50e121ea469a400980c2332c69a82571daa0164135878f1cb600cc0b487730f3e00246ea81a50e2d00260308ccb036a01e47a580611996095c76a826b0f1e396c0198d3500b205a43b88fed00123d6c3328fc10e12086c33d83371aea048c1a28cfd09ea19843ee8112868b15640248f130cc20d123c7cf4b0f03141c00147099e961c24789866705ad1c260cb8f4b00c2332c69a82571daa016400180350e123d6c32e87811dfe141c72d8267010a1dc47e08fed04560cf46ba81cd19bd1e060308ccb006a000c13581690ee23fb400485508e131c247a5471783e210f4104470984da000a2acc04908c2156401580c5090519ee0308ccb04d600cc02c80850ee23fb43b7902b045618a43308f13095218be79b80611996016424c8e091e4d154672d85078cd240f2282c0030dfa13b681e86651eb5135e33a80530f05115e41a8570873319d40298482872b02ac68743338d460a0a16bd03d0005095e00182df0d1e3d2c81e81a9a0e2000e0018f4a82cf048c1ab81568177013c1af845681730d6411c407f8f1e1dd2001cf5703523c9c0018ed5017602e4789807f1d32095c2548f3680ff02e47898f5703523c9c33c8061199601fc05d807502ce396c25480330aa23cda0b3c0530f0d02e67ab81a91e4e19e40308ccb00be000c76a80bb1892312c01a90510112141428384ff0ee21dbc7e08fed1ef640ac041848d1d321c4c72d866109ea11cc81685e30a52022e27288131081020e33d84ec80ff000c76a8f5700c2332c69a82c902ce3bfc16b8f7b010601fc74c88331baa022c05c42d782ce3bfc15580611996016405d876f01110aae0308ccb005a00cc0188e5b1aea089e33481bb86ae08e20b3c061199602ec7ab8227006a3c4c2558f410376059c3b7800082cf40ac0b3829f89323c9a113c06119963d5c02c80bb02d21dbc815816703523c9a03fc67b00fd002619c80088353000c76a8f57093e1b6c79b408b8a0614240458f3682d301840448cca8143198481640098cbe08aa001c0091cb6089c0308ccb000633f401780a101763d5c04487711f8206a40b48f12835319847fe400983521a1c00442279e6e127c004cf271eae19e40308ccb000633f401780a101760224828876f0a123dec69a84e9001106a6334869682d312647938679005e1542074c323072902860308ccb00ba016474c84e91a69022e24f8f2680131b2c0d4400382163cdc05d8f5700c2332c0048eff01163a6434484e91a6a016428180a11e8206ec00087710ede3f04815808302ce3c9c03e9005058603a400190011eb61624051c4991e2502860308ccb09d234d402c80bb1eae12ac789803501121dbc815816709423c9a045c0bb1eae0184665805d0cf603f469a8503059609143d690b901d2000c05040098c5e3cdc7ab80611996002415382ab1cb600cc0518e990d1213a4419808b1a6a37543c08f26814701846658f3700120a9c72d8033050a02ec7ab805d0cf602240308ccb00ba00cc3b8876f1fda3dec1138247065a33fa004c00901460a7c3ea81691d310a7e0308ccb005a00cc11b8e5a83e70e6404440a3801202ec7ab8061199618dc3348e5b00661e6c793808b01463a62045c07d05ad002605d8f5700c2332c0048ce11cb600cc3cd8f2702d23a64274883300fa34d46ea90050e12016428182c301160a7c05c416981763d5c0308ccb0147028407e8d34814319ec02e82cb0112416c122400987fa0fbc1f8839d01763d5c0308ccb1892312c007802d009a012c0248f131cb635d4330879b1e4e1a1c67380091d32017433d808b0ee20b047f6815904560e6c19683ce80131984108845900c2332c6248c4b09d2401487f88331a6a0b0c1b68dd500b2047404587710ede3f047f6875f0e2e002481684730456028c05081690bfe07cc26b853d06661f323cdc0bb1eae0184665875d8cf2154627f90508353091474c40bb9eae018466580bb005a3d2c0d48cfd009a012c0248f131cb635d412e826704d2198474c8ed51dfe13a44198d351baa01643ce80870aa21dc47938fc110be33920d4cf4b005a003c0308ccb0eba3b54130826b04ce3a6477f8e5b0d1220cc029804f21fe37547898d7506da016c0cd811d010e1dc43b78fc10e2e05a40d48f37093e3c9c2b584b11e8106a60308ccb0f3606a4793475d9e9600b4007806119961d7474c825d1cb6014c0278f131aea268c79387a51e6e06ac3cd47a58eba3a644d18f2700c2332c2588f4103661e940828d3499ff0db41e749a399ce0184665805d1346021a673c061199606cc672c4a11e81) (ReplayFast.packedGroup 6 0x1004186843e9c9b17b47c24e058df61024356873b110a221c3e587bb1c09392e05a812f1c6d391e06781e68b5b180c2d6861e850f001c3e58286853f3ab414f8dee8d271a4c1284e418bc21fca71fc6bf1eb90b3e11e82ce85a709c407182d29a37346c44246218c0a188271dc30b1da138d61dc8e049c671bf439a4d1d9a3a1cd2718c609202538be202822307720d22715c6c510d538a62138315089d38960a281e49c47038c710c2d305ae143a6c2c4271b0938762f3873e826f09c409b4e1b86163ec270cc24b07a51bc63788534867717b419d800b8eae002a6eac0b51ba91ed600387b50525385e03c824e9c1719bc11a42cd847a0b32704c40f20ed381e27285c50c2d38161858223052637861f483409bbf103c6eac12f03c91b8644388650dc1362e44387bb1afd36262ee859b0c2d20560678fb88f9f167c39845c986861f1c3e78007102a17242a44d85862a3e926c1c59b0a9135fe1388301052d35f635985e70e8135e62f38846850f0fa414383409aeb1004186885707ca3e226a3c43f07c60d0a6a2c4c509c9350e29485910ae934d630287549a3b1dac43c4d1b90561522106c4250419346637d8c489a2f20bc43b4d15863a0e8c3d34ccb881a332a121c415019a079409c814304861744048802b20e61ebc08080b29a2722244178d118a36185a686c5230bd6187a05fc0c9017d1f361d887cc817f02fc0154d0b8baa13da684c30f1d4d341626885449a031dec4444cff9f3a1cf267ec31d0e021e9a160c5e50e620b0439e4ce7887e3e1c39f4ce585561382670c4c509c1337e2088ccb828a1e6a625c6ab09c1312618e87a7880e1e9a3ebc4210bfe058c38a81f506ea1f5c3cb49d18d1e09424d1c5ed03d1217e28b8f628f8310543e047dd8bce1cf2298c53102591f5612e8e6a8f9b0c3c21f47c18bda090a3d7c0cd03ca0af415b81430f511eb630080e303e91ea633782388f4f0d0c3e588850e791e967c987388f3b14b42c1479b819a07923c7c4c50a1d1e0682084f680d701ac07c477f911220bc30b47178bca1fca384c6f90e7119ee1ad87068ceb167c32cc7650e7118be20a82428c53181c7be4589a1320a4a19ec4330679155620683170aa915fe7d683428ab30fe415c455588561d5c22945518bca1be439e454382a607a2282c42b08a113d6415854489db0c54213845286df17b4834434582be0dd219ec0f5211d0cee3ab842b0bda103c0f5810b08a50cde344825085af1f1440f42c18ece2212155c7e511110a7e339823484af1d9c39a42478df23cfa122c88710261392121c0cd03d5089e15b820b84f61ae20f9c425078e3dba0d8c5550e0d06a60278232834b19a411a411f8bda07aa06fc1bd210d02ee33480b7808a08da038c0731eed0186340824480130494195400380c2332c001800900b23a6402e80710f1e396c01980890ee23fb47e080b71e961264789866108e6141411540b79e4e02dc001800900b23a64340806119961e3c72d803300ba01c406c86c51892312c04487710ede3fb47bd82290456378c1228405063a107c13883ed0f820c0416940b79e962fc4001409f8c0a1d42038c0090006018466580591d3209740f9405980ea01c2004c0611996002474c809f00b2097406f804f1cb501660308ccb016e3c4c01a809f1a6a016404487711f82047c0d28197039a06fc7a08dd50b1207c47ad80bb08e61dcc3cf859b041506967a580091d3201846658d3500b202dc789803501121dbc7bd81a5048e0db408f87711fda027c1758e5b07a61984196822a834b047c0308ccb1a6a016405b8f13006a02243b88fed013e18a47a582eb1cb608ac19683d300c2332c05b8f13006a34d402c808900123a647a586770ede3dec1b68243058606a434b411f8012047c1b681a5072d047e113811f04ae06c40ff860d0361095e04f811f1dfe065c0e08f41034a01846658d3500b202dc789803501121dcc3cf87711f8216247ad80bb08e6166c1d4820e834b027c0308ccb1a6a016405b8f13006a022409182270ede3dec0048e991bc63c9c7a5846300f6069424f8110834b01240f08fa11f19047e77f8061199634d402c80b71e2600d4044876f1ef6002474c8dd5023e3c9c7a582571dfe002474c8dd506de018466581a5044e34d40fc89d084af12840eb422780061d247af41b1813e048c0308ccb1a6a016405b8f13006a02243b7902b00123a640c5818f00f6159c7938681091902ee05b8f13013e198405d8e5a816f027c02880df016e3d042558f4a826f001c3da829681bf027c0048e9900c2332c12e82631cb63bfc1138f4a816f02dc030857f199502de7a5876f2056002474c8d3509523cdc70c829e8147190c32c409f80123a640308ccb1a6a01646ba803101be3bfc13181b1010a1dc47e0809f0c521a047938f4b09423d04051803110bd027e69a8061199601640048e991aea00c406f8eff04c606c404287711fe23d2c04f80b71e2504760258236816f000c0308ccb036200c42768543067604da04fcd7500123a640308ccb006234d406f8eff04c601640d880850ede3dec8608ed51e96027c72d876f20560474317409f80c2332c0188059036202143b7902b0c5e0184665803100b206c404287710efe042c67e809f016e0a140b441f38f1e396a0b4c67500a608da08ec7711fda01846658031066e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ef28e2c3b507462f8a8e1c7010bca04c43d351c1880e38728dfc3b5077629028acc43122b12ec61d48bb086670fec174c2e906653d9680e90f91eca40223f1c7e311161cea8dec66f05a946ee13b8f9f057246e602591b78cd208e216ac04504710b4616a83e505a146d633286970c861c12886c689221946ce34989d10ea946c6029877ca35f175427951ad88ce11842ad51ab8cda12f28d4c4010525436e36890da852f100414b51a78dae3aaa8d2c413023b051408e8e24a347102480bd0170aa1468633287030c861a5a80bc59f0df21d92062c0c5202d467e334866506cd2b6e0af815b15b5467632486410e45466e35691868fb31f6443c5199a1321cea8cbc6090ea933a67548def052233a28cac3610ce608da844c66f0d750b961729088a327198c34b91918c821aea8c7c18302fe00aa88bd11700f20bba88bc2f505de1a3c87f4333815a0cca61bc59f186d16162f984130b090d1638a83449087150c20985f306d6210c361911720cd46364ca899900550476339811d06c1455637b9154a3173dc42a8518990fe1542339c3610ce60d928c3c409052e461684c8740a1a30c8c8685183881215422dfc6cb0b7d348639190de9a0f1c54294859102c615d2629cc531a4209a468351818782230a8bfc60d1f313f8e3418fe28fab37e43ea8c94a25f44bc58283c3148145f664d8e7104ba380a8bac411069645d28bdc3ad078628d28bcc26b04c239da8bbc323072145d615183faa2e707f403981fea2e310440a780d303c945be8228738a2db01b40c55019a07a40628b5c697207a1a143a751698a6a17628b3c34f07f5459673e8c8904d237b28b1c5351f71458603681908ab308c42ac515f93a21a4c3a7515d80de43fa7cac5931f2907b62f881ec90031a4c400824f00f2161a8a9d15317f53e06306901d21f207f40ff86c50e1e056406c8f80a2b7100c39e51598e421d528abc6d320194556110836290bb10dc306885ca2a72c7411e8baaa2a31b1438790dea29f087c88c4ee189be3b82685c5cd1a1545362ed8f84a29709ec1fd47e182e61f828a4c6ad04e20a4a8a3c16d0a61451618d8006a2870c947c551418eb243e289fc57b0b710b0637c859f058116160a78584a27b11dc1af513b80f2094a89cc60d1ef944de3818364a26b04fc0a7802aa2670f041d48a34a2630efc1d48afea1df17bc877512f877e0f044f9512d8836107454b50838d3a0ae242ec85d00ea420a838c63720e144ae1fd827b0da944a61d48ab281bb0fe41f980dca24f29740b189dca24b0fe41f98362a24704ec0154f9b83fa3e6c0c85121946a2fe40ae8ab28deb0c9c37a511f90ca1fb288ec931126a194a88dc6ad16a14466192802aa1af17bc23b90cb0ab51f3e37c87ce8e3f1c7c86b5117827e00aa88ac2f1221a0bd2889c04d098103767d080dd07f5444620e84191565443e02580e4a213106c884510d80ea43fa884c41916fd441e1fd834b056d440e19383faa20318ec31b8722a1fb0fec7d0827b0ca5439e20890e6a1f701e442e50f7809a120a879c021032143c6037824ea1df11dc27850ed815a0a0a875d0f920124072874c4770b6a1582873c2b921cb0d2c1fd50df8c1a10dc3aa41ed82a607b286ec3570575436e3698652a1af1c6c32950af8be242ba869c3bf15e9396e2da8e5aa1a310bc1fd45438826150a865c5d709e138763558e1c9edb09dc7b650c98fca1ef2833c41303d1090e66f82429aeb1ab46ba4feb84c23faa730c4651cc1360e2ee8d828d8700443614fad8bee419a7b1c52d1ec5381628a8fac8f170ee470241df82521e2a052c1df0149028601f80a080c301a403040df80da037a6bec4091af9150e2f885428563012c15850c18852423a7c4c4031f1142e62078f6699b719c466d50b188523dda857c1e903d6029c7ec507d819e3c4a83dc759203941de2098f66a0df0c1c81a50678b1e3e522acc4110ab20d8a82cc4030aa1414e2f981ea90830f841ef88409f1f17f42948f8f0ae5336e0288cda837b01b409181bd03211f6e33587daa0a301cc07c504f807e1984114501f826208aa15ac04b0569219e3758866a037198c66a9019a0861d52808c68f21e90ad633782b5046d403e1018201130d402634586d4817319cc05c4ffd84ba02227f8c00f01f1336603a80f891cf239c4ba8205135101f603e8cd889ab13543ef4fef835e15044f74fb589b600ec145866104523ed48164feb80ba42c40414fe38d0a1d5211dc04f04753f8602f904f0c593f3e34e905e9097118423184bc8e9b1d344254fcd845e0ada042c7a301093f1e36e80048fef086c3fb4fb98d4217627d9c5f1015e17627d8c181030a00aa1afc52d0b4e157211dc35f04753eb62ef8d449f4f10bc305818703f93e8e26084b90d0e3f420bac42f02ea07e27c7c50b0ed220e27bbc60b02ee07f27b7c42f030607e22c2c0d503d90a662eb85d50b090a5614c83dd05293d8e2d48e5a912708144494f5f882602d408f4f5b8df63d727abc5290b2615227a5c5e7048a35f27a0c7e9087d3cde85f83609e4f05141b34eff88020bfc77f423b8ce608ea17bc6090ea10bce17b83f705e53c4e0a390cc9c4b104c71248478bbe1dfc4234eff84e20a5a76ac30b0dcd3a6629487de9cc300ac32684cc9cb7051c2ae47fd8ffa0bc229cc5390fbd395621a87529ca3) (ReplayFast.packedGroup 6 0x7b23d0c6450c7a007c00b8e29089e094c18b8697046e480a2b1c12f20d10d569368563025e1e8446189b70262257c20983551332192c31e81e50212033407d86c124b626b44e389b70c7a118c32787030df234cc79a85011e49158e097846708c217c42b1863d0c9e150c382455d88c2119c2ae526d8f42230c0d5924108c6118425d85210c9618f435c924d198549ae2f8856286cb102c1b252698daa437a7bbc6450c9e1c8c48bc4371eed1e86097925d0f42162e4c3858d0c7a118c32784671c8e271c4cc85e724d225b420c83a9122e257c38286fb24561c3c38a89bf0c1249840e3858a922f271c4cc85e719be150c49a89b70df233fc1848916a4d3271c72389990bce193c93383c90646104c2a18672a4cf261c4e3858d12be0ed4932c6fb24c71d943f952618eb23c0a723c5f31c8d497e37c8cfe8f4304bc20781e90be64934325863d0d72271c85c89b70c9e10e40cb846308c21c0c37c8f251e2200f404d8cc900be083c04387a10ee94976322863d08c6118492e4cff880633fa7cec4071f3a1c5a92ec09b0d2e12f24abc6f912ad0d9619183c706c90e4619183c7084a0e4292dc9c70d6624d292cc515108d255e37d8956a4af0da40e68362a4ab026c9095253931a444c2f99253130e1184233859b0b4225f472d88aaa4a7444c325863d12e61ae435587591e8549463ab862092531aac35689289d17096474550498c12160a32dc427209108a632d8228a49f18242ec4475807e11d2926c9990d56271a690c6450c9e05dc690524b886607fa889c5ed2225492643286dea48f0c540f95245860a1b92229c40b08a5490e231851308c212dc920c6450c7a1a5a4c7c5190a36263a889c6051f310df6020911286ef0df41bb474d80b61d3291fc4090d5a178439f523d9dd2099475b49a9935223cc0718944a47714a42448f568377013c0dd4167809e059a32bc12303820642236c6570a7e13642364229851a08a21a7c40f03c900261a78008a473181c21481fc88eb198423a512b88223e2c8955165a2ca098c12d8c78a46f033c14e52359212242c1cf89069ffb00cc7fe5233805e021a918cca103463182116c03f045948be9178c75194a096c642522fa45e09a41318de8a45f383c12e8e78a07309ac1348dfa88eb40e423a406f80de094a916c6af15d148ae439915a89a7166c37c85e70e6e14a42fb8d89109a213c3198f710a8a1cf439c83df09a61f7a914c86510a5489e1cf843e90ef20ec43b4d1b8e2e1c0468d407580ea4012683c5ff1a0d396e2f88e5aa3cb10848f25147827a451a912c03300091b8618286e09c6b101471a47af882a1eba0d3c073034d3a0e2099135229e0da2734c2591d0531c66388e688ab319942ac52238406237a910c5a11395487e204873ca43b081c44748a7840a229a90dcf7111a504ee135826518e5040e09d8102a433324412e8e66a42f19c4241466d89de19b290ac78d0b01484e0a281d8a42309641338c7ea41f0864907506b881641aa0f6c41303d9480689a81e89bcb3794900520f843a0ae24ddc5e10bba26ea081c5330205483664882631ccd482e332866906c548269048a3d0b2e303a904c59d0b1e28fa903d20714b6165c61c52078b3a163c52f51798b2a166c56a51698ece1cca734cdf71cd209746494de5a2f2320c12f8ca299030c94193916898e33794640825918e1379613382611bc913c62f984f0a3e32a1c56e86b3158d448e065802a82070c9408150fd882243f2770cee11dd543de024912294d710c43aa466d8cda43da534d1f1077e0ea45344a6394c629aa872c5a10b2a166c52b435186a243923b1c3230ec548164f383a913d1480e901920504b609a464152059cee097465152039c1a379c1318c7287e70fe41f98368a40339ac64a82631d4d47fe2ca859b181d47f62f085df159547ee2008403126d47e620991199f4244641fd51f78bf61f7a85fc5a10b362762793d0bf1e4d414e2cd8ad8951f033c82948a78406229a535ca6b151e0bf453f51f59ee235e28f9c59b13dd43b6209864921da440a532c5a114c947c653583ad1555234e47288d31af223f28f7c5e10bbe177461151ed8b362b12532c59b1479298e8f68a6505fe298a8f6c303061229e289bc3650dde19ce3399136a3d717dc2b850f3803243ca7a5c6b308123d2a8f4c4090581479e2f8862ea3cb17fc0b181f4a3970af402787a8a38b05a470590a1053946fe38383391db9448685081a903c92b6e56d91209fab103c7ea51278b6a1c1a19cc339238a2f6a19cc6fb06713d8e2f88f628a0b103c2824cf387160fea56dcadb224d15762f8855c99a7034c0a181e48de70e1c1e8438b87161bca628d1bf23962ef20d9cc5119e606cc66951e386560fea8f0cf7d07ad39563048e548de704a4379832aa3bf088c582424f849e43c403c81d0a3bb19ac38551db825e1e9a06ac5f3028603527c3c403073e1c5c3f1cf8720690ce637c8bd4851310141448339065e1f8a8e7c6ad239d472e21c91caa3b30ffc1a151d78d5a3e2206ac0d503cd4756201873ea3a704c41a151d182623d5a031c40f00c5473e37d873a87db1f241a143358f6e0fb419a8292a39b446c61486af16c9446e355911aa39746fc1e08a28a3930adc34e866f0d71471e38a85910e610dd61d083748a5f14bc39151c58dfa30ea5d8d1c51762)) (q (ReplayFast.packedGroup 6 0x62c83485cd0eaa15742c6820e8abb25f40bb834d08c62054385846113761114289855c83170d3440a897d02ee11844dd844508c6144c014801f002e055c0f9818b117a1c2c2aec6170e9e213c101921a869b103c23182550c9600a432780250852271c4db860d21be1d2c141902101fe0fec1c3834f069a0caa233c4671bf6383c1358c7488cf119c65282671d51119e81c8265192d11862f8846108ce17d42ae855a8beb17c47cc881508c625f40bb88c30bea1114289858d0c2e1d3c4278f71040645fc469474f9162226c42388c88b17220c2c5826504b239da2c5cea704b639aa232c7f30b2a1dfa222c4650b161134222844b004a192c18a828308c604344be817712921e844808905119a246c13881db08461cdc204923f10fe45141fd458b88ca118c085825508561d4c2e68fb689f310ac3a7446588c6148404d84f90b1625f40bb88c30c9618f435d8017046e118c289864f2482212c2c685b50c2e23f4381884f08ca3dc445c830b247e37ec11189629173243c49d44f992fa05dc2fc85f70e1642c44d34465881622e492b446389f2192c31e846508c2118a4cfc40f0419263e132800489f34904325863d0d7a13e42c58f2c930f32f412e8e8889f313e44bec2552029255e0029211243124a62f285290262346a475c26704b2320a472cddd1bde098463648b987ea3e923c1c46108ce051c93546c181ea492a12ad11304a913e64c7817684ab05dc12a85130c9618f427c86bb11ca1ae227cc2550a26119423084f1131d095645c858d08ca118436082550f0624a4475911302ee255c7cc85f5124a033c27c492592be178430b884f1ee225b44698847040a24924abc95f0aba224c2f985f112da162c4a88f5d0df223ba475c9291172444c475492984aa22e43a38f990c361d623c1c6c10c9618f435d458b925224ec357899e84ab1b04325863d08ca11842c5825508c71aec27842558856118c12a89c688c7192c32283150da9095623184610b16444c0bb86450c7a22e434b84bb081e095400b86c1046e00144df858d1d6e1c2c73488fc8b17444c0bb88b90b1a192c32286d50f06162c7cc8987137e12c43858617109e3dc488981770d8222e42c688fd002e18f411b89bf11a617c4889817712ae080c44d923f1191255e18a911302ee36144ab893b1c36258a4abc929121f255c81748fd9202243c423891a8f07192c32286d5062a1d1c7ea46c18d82192c32286d5086a18bc20a864b0c7a17cc35c83130f051b06360864b0c8a0c4c36a46c18c96191436a88e5082a18f435c86c091d718348bf84370be207f487c860d11d644fa3c1c2770c8a18f400f8017057a0ae407f878305dd239623284610be6035e06b84f28cb70c4432d48b988ca118445c85210be649da45cc9bf222605dc325863d0d72157467d88e5117208144af89731a4225f245cd11302ee26fc2ae8cfb11ca080c92e88b9081e444c0bb89bf0aba33ec47282030bf6192c921864511fa1b54714839d0b36362412b885091fb1be492e88c891cb192c31e86b9222605dc47288fd11de3486355824699f717c48d642478b36091a4dfc64b0c8a26fa4e3c40f089d083e889817708c600a400f8467041e160c390818a937f1b544dbc0f50e9522ae2018e1c912726dc44988aa936f081c91149ad8506478a4c3c5db1f3125462ef85fb040a185c423897d109e24947b88cdf0e2e25424b6c973040a23924afc8fd040a263249ac81310a523de40b861691d743e47be8f76918717842ef899e917b118c233858d20924392385c5f90bf623aa2c5c5f31f31114637d8f0286ab0f1c228424588560fea107c5a10b2a22f20bbc9c70b1622144158245032e05dc4c3820f0f3e1dcc85c89b7002e00a4012801f081e2a3c8c685e306aa192c31e84630aba1be47cb89bf0d7249343048d731e4a3e640f18cfb0136332402f92328b1705dc4c38245217226dc4e386f902ee261c12290b9136e005c0148025003e103c547918d0c96191431e864f1afa447466f871712bd157631e864f0e0a150c38142458c7a193c12285f10e061572122c9c7002e00a4012801f02ee261c2078a8f231a179c92681eb0c5e02d449a89ad1af2145c26282448abb05dc4c3840f151e4934325863d0d72005c0148025003e46344e388c306aa11842f889b70b3e1be479f8d731e22078c67d84db1e6a12c47a441778b1615744af843906aa18f4327817711ee150c8078703118605143ac8d7682ef271c201917f0bb6162c39e88851056183421b81fd0aba257c1aa8543136e3e5c4df81771f4e46044b684190e1633fa4a4c64b0c8a183421b874b1efa07f407a86d51a41162e2c589c68e1715744af8413151e0bec32586450c7a193c35c830d060e44744a486c1819a3e7a2c5c55d12be150c937455d938e0cb41aa864b0c7a00a400f80170c9e00942ae89b70e161c042c5815724ea391c360918d24b635ca2c5c9c70aba26dc38085e5065a10e41aa8463076a41643d38885063a20ac3b3896d1f2e49ec93389bf0e1e05f42c3455d887249f446181470b16157293ec5f1040245fc47b527b876a1cba93cc6fd1f2d49d60148017082a49d2199c32b066549de06784f2a4eb0334939d1e702ae079286ed0dd0e4d49c605a8d458a2e3512937c6f9136d49b6325863d08ca11842f980cf09f218bc35d4999819e) (ReplayFast.packedGroup 6 0x34c44d488978a3217847ba488f8eb234ea2bfc64d0c8e223c10082070afe23cc4db86d520f515fe44782010c9a18fc00a80270046181415f85ed0d7615fc3a5810501fa37d471b8f830aa600dc91b84cc8aff0afc8fd82fb119e23e435683c10afe02d4067829711c115fe2f68015004e38dc7c1812f02a63c442bf88d6911f229c45982fb0c9a191c00a821d003a009c01182bf0bda225c67d889f0a86104c45e8f831e4a2a3c21a810b01fa223c45686d51fb2227244fc8c50806227c69083b5215e40a47258296914f22cc17d88bf057e229c28c88970e9626dc06c889d0b7e3dfa15fcfd5057d270e48588cb040a245215fc21d0432033415f499b802a009c38685b702ad229e453921c926f459473e8e1504ba32a2493c99b126e24c43558921102a249a4cdc99b0d5a251440a8988932b086c10c8e9b1cba097466649459386081447c48d591aa08144a2463d883a081421f89950c7a270a498c8cf040a24c284dc6b3213635e272fcd791219333e10d82191d3a397c12e8cce8b1310246bc86b30b1144fe37d8efca26b17843bf8716a2470efc92f511d88221d8a6c0cd810bb1351e442888b0f961fc46a35029876a100c2bfcf8920520f8c2bf51198d5a3d62122c44b0489444e1da8cfe857f105415f50fd8aca4852856c5ab215943de343905b80f63f42808c2ed20211916322905b010521ce2f086fb10e61fca3b2c3bb0df61d9485748fd83f607e42e688fca1c3154c33650db8026003c0c850c1a47a001285ad18b109d1ebe66f87ae91df163c477505f8602417a041c05d0105062e212818a82cf06fc0b3422d8cc208b206ec3f701b90b5633482d49f03107c7c04335880a0cd2144c29105113e6e8b98f9a91a7104c46950af880a473a839c30d23ad0d161d78344a0bf10248a445598cc61562824c759105125b6870896d0e9535de82482fb1aed091610e821f0489009620a8024a093398c490830f11fd3b6e3658eda9bbb1a5c10d8ddd20733b4412c8e9491cb239412c826718f934ee32686471a75403e1cf831d23b13ff6216839a9fb3038c36585171a4d3f56326863f1ed61ae27e7c19707ad3ec63658e209f43148c3c04e9384b23a4a7ccc5e50df216449154f8d9b460dcc76f4f7f918a081c4e14f77863a470a733c5e122b50b2e2cc87150e610b2616582c91ccd386e10d821d0866386a792c4371f41398e2158e629e231bec46b4ea9933624dc35589269d071494386499b8d5a1abc4cd4e778b1639a6323863f0d2d398e2078fa09c3703d41774ddd8432395a6afce0f1d520a2c6774c5d91ca322c12e8e6298b331740d781b70372316262ecd5f194206b462e4d5f836a06ac6af4da7836a067c6d34297910e222c3dd87f1052e0f9421f48e19c3a23823c0c5eb0f0135de326863f1ed6105435c920e9a7726dc36a901c92830b2c4a04d21913e1bec4624d1b920e1bec48c4cfb8d5a23121bac31d06e9320e28b878e98db1a1c1704c618a32146c5224af185ea1fdc17749bf82c60e8c38a84211efd26ee39b85e50eb5269e21980f503f1263617f903493031c5c7df8d8892fb178c4bccd050fbd25ce33f83d292db03b400b4949881e17b408f894903d1258e0ff91731095257e37e854892a31c7438c8652929348e448290c0927718143ab842b0ea12496303908f002e07f248dc6fb076a48aa310c5ed0c411e5e4158796921f0e0c87842b385460acc1fd408384c2020a482c0a70092005a480c1ff11fb0fbc0f548ef8a5217dc2b948df8bd6148c31140718ec61c8a00bc01700e1234e00b9200919b005c74148c9802e43f2461c017229d22f600b91189173005c8fc48b1802e43da44dc0172269224e00b918e8fc3005c3f04883802e436a421c0171085037600b80dc8e3f005c38f484b802e42ba3fbc0171f9d1f3600b8fb08f43005c7ec40bf802e02fa121c0170485069e00b81a68f07005c839477d802e417a329c0170ca500ae00b802a8e9b00d43a641c58aa607040e2474f8a521c9e2f28d1a8e171c2c35686ab165d1c2e5e486af1671193e56584091501192e344915c8c8b01747fe463da3ea1fa22bbc5ed1bea15dc0fe45f58856465a0b2c05302d205943be429584460a52060c0170182448a2cec017018e3e322aecd3b18b20664630446188c227a41da89e488c30eec1e08af0888311042308b150b2e2c4a230c59d0b262c62220c9ef13e6163c4f8420fa412083a12ac0132169083e6088c150b2629020bbc3ff0f99005e8898461041e005c325863d0c9e05dc102926d04aa23bc4b6895f0eb21ae4381844084ab252412a420fa22605dc00b820f0c1226042ca860d0b9a25e428c85f924da18bc492420f802e444c0bb825512f214642ae858d0b6a083a2aec01724a63e620bac0f502e9083e12a8177002e083c93688df12e625444c6446390562042230c54304aa18f432787050f05111613b831305e9110637c86ab1eb90d3630586c084ab005c88981771126083e12a901d0eb2005e00b83170c9618f40668815069e1ae439381bb0575007e212801e83170f1c7fd4029884e0c447d54025819a0ada00fc3c701d1005e0c5897d02ee118422284630a26192c322863d0052007c00b8025102a04140868315021608dc34b82830fee0d3c42581570b1a16e486c870b11fa480c220867e83170d3422282550856))) (q (q (ReplayFast.packedGroup 6 0x3b410d8e4692072a3c479841312b123ce22c845f0e2e1c0482344579166115a244c4890a8d20ee2f684151ed2030c0f480d3086e1ec23f7c307080615c628b890481ef181429280f70ae21c343f788fb11da23342c8859f11e623c23f7c5250c0a1c3436084370e96438c8b980ed02b2240c483858d0b6e03dc3e087ef0bda1c1448447ef88be116c4d7894b1382231c49c841b0bfa0f04728857310761fba484c8cd128624ac4aa841b20e5241e2928df4920b1b2c43549038a4a16ac6fa48ff8bda10547b487e103d123e623f835e91e7140c448450d916620d42b944a79af21acc24ec8871026139a07bc57101ee127446e85ed1bea262c856858d0b6216dc3a590e312fe25ec4548929129e104c83387e1023d12762f6800a81ef147c289857101ee1d5c310845908b6129c24e8f0881ef181422c845b08ba262c4b8897711ba179c355843709c220344098fc5110e17b48b9874b01b21434365893f01ee1fcc382894e918b17fc0ed845f08ba164c4dd88351189239e2f5908a91c3116422f845d0bce1f7c4068c4a91b717b430f48d78fbe462246ac09b03a515c63028570919f1c842c348cd88b2117c37c85e5208e41622b8c5710bda2326292861e8ae316342d585b10b6e23242b845cb8bca172a464c5ab0b62232431988cd0b1a17fc10088cf0bb623544dc897b0bce234c4c848d58bb6076c22f845d1376178c4c5899d11a7147c00548cf8bfe080431981db08b2117c45987371372262c2a3812f06dd23362c6845908be26c44e088cb8df217942a248c98b6216ac2c68835119616ec46289b10bc6264c40a88c8919716c42d588cb0c0217fc4d248cb906a16340ed88c51362172c4e048c9840225fa2e5c45908be117439b86f909eb13d42e548c588be116c0ae85728ae3076c22f845b08ba22ec45b85ff118a20d42b8870f127622a4463873720b2179468048c583b6117c22e89bb118d16f6305879c8a9b102c830454b8a9616f42a648bf9d16390a45ec2a106a1212642484609167117422f875a91630ea41d783a3143d226e2ce8d8d0165225609c859c9127181c31f81fc9107326c1318e7090ab437c218919704a9212e21a83131f55210e9248886802b00544b647e1802a24123e6c01512a11ec600a89248f4300544b1471f802a25222cec0150b39030600a80c0802f005400b4705802a234a329c0151199194600a88b08c8f005444d463f802a224a2d6c0150fc10dce00a8882856700544214245802a1c7a121c0151095087600a87cc843700543d040bf802a02fa10cc0150485069e00a81a6839f005442a4135802a194a015c015005502e615982368047014c05c4015802a008c73183d7039e08743b180150046398c09a41cf802a398c1ea8023839e005600a821b0046086473b41cf9cd2008c10c821b002a073c122809b0fa9073e01185ad1cc6073c1e4889512ca008c31f893d086a005410d821d05e21d0c10c87d51cd63b3c0e183731b3518fe0118015043640c20e7c0231cc6073c2d6c30b1aed073e31f86510e0a073c01180150c8e087410c8989129a22cc83685ad1bfe088c3d889209167073c4c4863f0ca21c142d680151d99073e0118015043608640e78e690fa922b60f281e707de229e2e681fc839f07240e78439112a1d6430285ed1c6e042430f489f84ce322244ec26118f1225e12f826518d1225601180150c8e18fc6ee488f8ad23ad235dc7591dad1936067863d8a4204622d6c6fb1299140e2f685ac848b0c346bb4023802a087410c82451cc6242c01188cb0402107444a8e4d004a241c47f90731231008e1228e631216140c3268607002a18fc328863d0826241c3828d1b076a008c756464d91fe242c00a82ff1c36240a31ec2451cc6242c08f80b51232140c47f8401002a386c5478903121a09c484d45038f8209161228e631385091648a8015043a0864731890b040e225470d802523f6240c47f82ff1e4a18342098f7d1232241c91a89091f0e40d448987e920fa3dc472f421f82021d2a013ce9104ba330a011d1e1079d00762098a8e802b1934323863f0436086400a8315062e1b5400e8023004e333c35d89951d521b5c29089870009009e00e864d0c8e005418a86d5062e18fc47f891112061b2c35d91191231008e00e864d0c8e005418a86d5062e18fc08681010d76008c10d8f391eb234dc74d85031281008e00a83170c7e193435d8107021a007432383150daa3aa401184f70baa404a011c015062e3aa408085cd0bd6430c493401d848a0056013821f11b625d432686470c7e007401180150daa24f407c80e30d961a5c6964015804e0c4c49084351216005410e801d0046262445c878b129915fe7488cc304ba393a10fc64d0c8e26dc36a90df0e9604048718437004e18fc10d8651043e086448583190d2e23249018387079d0afe3568896804f193431f857f0c7a181472682bf0bda1aec44e80270a46033c7d0899b1c8d009e00a801d004e008c730888f0bb122762f68f130b66042c845488f8ca2009c29a85250b5918f62bf82fb0c9a18fc00a821d003a008c15f91fb0d76223c47389271262251444e8435138622e444f86c5112e23cc4ad841d07623e7431e907d1365227e44789c3086a249c31f864d0d76086c10e82f902021d644ca489d85f61934323801d00461b5446a80f90d96) (ReplayFast.packedGroup 6 0x18bc4ae9073126513d607b82b3124a26d4253c52d0c12438c0c281810e9616747d9892685670acc40a8398856703dc304842b056623d40ed873708be117425389b50a86257424ec7f310fe12743ef44a781ee232c37c882b110a487c39c89330d563dac4cb42b3881e03dc3d09173136a179446586f911e620ac159449d8c0226aa244c99311e224c448189b088c735e417f87e288af14cc0c0813f20b90f8628c861686cb116c22e85110a3223da1a3c45908ba12748ea401f91460d9407b801f21723f6c7b38f1307e20fbc06380bd05220d1c1cc899d0bbe27121ccc0f70bc2179c4cb4347816a03dc22c845f08ba0d1c4e2899711ea24cc39b81db0bfe1acc3ef880d09cd0d1e05a845f08ba17dc1a381db12421cdc10287df101a247a0bcc16f02f216721a3c34711f50a468a389490b5a07e200fc3651146007c07b82910bb616ec2e091ef1f0a13d44e242918522050c09c83e1073223ea1f0c2910272050c097845908be0f842a38827103a0d1c0a280f708ae22a44ae4457828a04e40a1812f08b623bc0ac894507d7252447e43e191da0e664a4874a852303dc22f845b052226d44dc88ed132217dc1a381e5115a10540ac892b0ae63ef46bc429181ee0e644e2899711ea0fac06380bd07c20a444c243eb81ee116422f8e2503ca257420a8701126615148228d7c87c303dc22c845d016a031c05e80cd0b5a24cc4d386b3128e139c8648efe87330e6447d899d07c2031c05e883887c3116c22e81e703ca22b42e683ef02b207fc06c89af0a2a3e3a1ccc5f708be116c1a38e2503ca10541cc88350ae6056445688a911b10e6622c845f0c663dc42a2870112a635e448e4347816a031c05e80cd1072116422e88d1094e238a148c5ad0731007e1b288a308b2117c22d81db0bfe007c22b8923116a1e5c49c899d05220d3c05a83470ae620d44078845135d0d1e1a7815902c625bc4cf83cb020e0742148c45908be117409781450a8e12244b0882d10620f841f588130ed6143437e846309c20a441a3493991460d9400f89b88f2f007c4dc84571246007c22c845f1272086418b80cd133e043c1a7896f01b204bc8f287970a8d248e2ee85df132122d61b288a308ae007c490450d8a2a26ba22bc01f01ee271200fc5ff03b603dc22c845f08ba1cdc45a8f851c4a337c2ed80b50fbe115c286880d10fe1c3c0ac8163003e247c10289331282265a48fc45908ba248c4a08970803f007c4b38d79123d22d639b85ff03b6117c22e84f523de22d43ef882710fe232c0cb89552382244227ac0f7136a13d44ae48a386ca03dc2f9907d102a033c7c281eb1c8e03541f78139120a24fc47a89c5114626d44ae81db09e924fe097893f128a250a482c1eb07de25240fc890102e624142d6494981e203b4015494588be23b439388d89287005447d493f8bee22d4490c205131522d60ed820512f613d44a748a98bca23ca451c0f70bfa26aa27ac73708b2117c22e85e50e0213d2244c45908be11742ee8488907316b4871436586ca03dc46088390bc2231a41cc0f71182116c22f88390e1e47ac7dd88510bee185c28c88b49073231c39b85671152228c4908159031e10dc41c49218e6e03dc46085f708be116c4a1857302c624fa454c73701ee23042fb845f08ba10c441c8159124222440ed82050ef622a4444801f0fe622824a1c45f08ba20d43ad81db127f438c448483981ee23042fb845f08b611742b9850d1072076c3b488910c1a437c0ff86c501b2144445a4935923210bc2f881f903fe05fc2ea859d1136249a48cc0f11edd0d9649f815d12320d9449a820702b2438c46e493582ba17dc22c845d102a248447688e30be2177c7db80b50ca6185c49a84e2927f0d9448c820308b6117c2fb85731f76214441a8f71101e081c22c845d127e23b447d88dd0be2178440a91e71f6e238c46880b512831acc273493f8bee24fc4bd898b0a8617848f3894f0c2e248c20385131af21cfc4b886a7151e033c46283ef1a1607fa49fc5f71226185c49e8815132214544d049138bbe1784489493d8c1a229a498c8c50e9524661b280f7136a24c447a81db040217fc0ae8985081e03dc5478997138a1cdc48c493181ee116422f845b08ba438c3a5860d086e056403987a1082a24cc4e288c501da26ac4cb821b0bfa179c35990cd0ae602d441a880f09cd249e10d90cc920b175444d48c581e22412453c40f08521e821ccc429114e41a21b2c8c501ee116422e836511ea17dc10385dd11ba205447183990ca6138435588fa8ca703dc47a851511d10e6622c845f08b62034408881d10560e621b2c0f706ca438c3a580730ca6271441585e511e61be4159c88512ba1ce415986ab132d194e07b88cb13890e662b981990a8d0d962ee82070bee14dc2b3845908be116c871874b02b223bc41a8fbb0c6621442a385450c2e04bc0d581310dee249c07b8459069e41a42dc85f306ca146c4a94365814e01cc1b290db0ca60e6407d8cac924f25dc28a8e4712e1249607b88cd130924860ac90e2918b231407b82031389118e22c845f08ba118a22bc45f08b6115a48cc5e70a192456291907488c7178c27184630a8d244e40a899c9197116422f88ca9223264485c88ae921b116422e85e719ca35e2485c6031a19143622f845b0a19242629185a4920f0dac2a188b6920b)) (q (ReplayFast.packedGroup 6 0x2bc266489f913e226645888989153166c5c3489f9162227a451c5fb158522863079048913f0f041da8a1c913328b41dd8bac9127425c5df86f917710e361d78af886bf173c1c6434786be424c1a346b786460e6a35ac6b70d6a04d2448d1b7236212f242dc6f90a9121167fc8043097921062e880b28187030c2e2c17b0b8920e62cd8c068dcb17742ef8ac48d9f1c04562469393a21a4c2fa46cd8bc217e4365861724521b92299c59b0a6514e6262853909c117160b8802a8a67146c2ef86f90d5640bc4428887111220ac409882f0c2e17142e184e51baa360a12bc3b904ad14ae2fc85151b1111ae2fd81db01c614542628d89109a213c7e287df101e143c285852b108a1b3c366846b0a66200c2464817902e3622105c2b70576198c10548318b861c9a1d0c3a11eed209e2cd8c129023227c6f6480d8036003c0ab47e3a1ca30dc52e47db849a3ff23e3c51f08ee16c425c4491878212423d0c32907350a462cf82908f3b1b2c84a479b8b723b1a3cbc6cb19051dae31d8e268ec319c479b475f8bca179c60f473d8df61be45e9471b88f60a72329c41519a518d6552870115a9184684c88568b97172c195450d8a1a007a152c3b90e690a6e14d82a507f5172e321864924d117060a281d48b771aac3568b4e81a7050c069834e8b4f17948ea4579825a00aa00fc01f0c6914ce00f885a8a1b007c3b044e3803e1d7a253c47f0ac1127679487db1e550ace20982b2866b3dc439b91d52066170419a4491944e0ec44f8445f8bf2294215fc409057d11762d083bb10e501c6881807087331fcc5e243758df6444a169ce2f07723472159c5ed023e07a40248299885e224c053908e852304c44af41898d223f4424a80772095054e4a481fe81ef10c438d875481571b2c21182d2803f02ac07b89c5015603dc0a989b5003e16444de859f118216340c4855f12b9062607b80ab02a626d42f28737003e16444de859f1182245c47a81db08be117424e4153815603dc00f8153137a166446090b9130a27140c4899707323c4c7ed80b50565062607b80ab003e054c4de859920fa23020a9c0f70156054c4e2891711ea26ac300829082a702ac07b88c1094e23d427180f70156129c47a801f0b1a14b40a987211356180430485f10bb20a640c481db1c12271410d87370996265c28b88e082a703dc05584a711ea076c00f88c10c1217c429685d90b1a25ac210815b075e1434207842b138a1cdc704812f02a6257418e86fb080e0d0c3e387d3000e0dd4137870f07f60a642c084911fbd143605580f71182129c47a84e38402261222cc5f10a5a176422c850d002202bc1b844598c1240821b2c4290c1614cc86c429183b63c4c05a873701ee02ac22c845f08ba033c066899707320d92055c01f052202ac2cd89b881570a4400f80ab0b2a2702055c4e30b1a3d8c23f857902f605c4015852d0be218242ec80ab1e2515e67b181470c121e7424d81d28a1b17c40c2821d043623e2271c5a1118d0a4600f845908ba178414884e30be2150c2d088a10a1a16543f990cd03d222ec44380b5082a44f44098899128222ba286c4e30a86178439b858d08be117445085950fe622ec43f850d1122076c8fb44e38b42138a148c5e10e6e007c22f845d0c22169c2bc887f0fbe076c14885bb0b36172a148c5e108ba117c39b801f0c2215e443f87df03b6169c29b82908af3169c2f0857921723d9c0a383fd0e7a1bdc32990e912e1194e2bc85370b4e0814148d07d052115e62d385788b9716f447645bb91c6264448b858f1325169e30a86110bc21aac2d34015886e00522bcc5bb122e15e42fd859b11d915e648b81970bc21cdc22f845d0b362644483895511da15e43f945bb8b2a16ea148c99111c63d9c78983f107de031c05e82908b7b391c06785f301aa04e448245bb8b3626c22d3c45908be11742708813110e210439f457983b634022afc145020638942ce817b0122074a286c60b0a5a05040a883711f66087401584910b790dc6305852d0be207ec48083710439138e2cd88b6891310543cd43478be214b428642b385660d1a1b2c7df126620344a042b38d6624ca00fc01f01ee0acc4e28489003e0acc1b2891309c50d96244801f05660d94271c98b040a081c47d8917118d0d9622c845f08ba0d9447d85fb0406231c40a90b9133a26e428d8d89109e203c31984e30a8e02d46ef43658c121d2c06c89af0d8217e41b286cb129514ce3f081fc8a1b169c2af4489803e2704159c2b3091225fc07b89bd0bc2116422e881513261aac28d890d09c224b440891e71056232c4d8448981ee26f42f08205119a26c424491e7134a24b422dc5f924b10ace15985e10e6e117c22e845b03b617ec10288b30ef6213c44482030c2e172c3f9850d12f6150c4a7450d902a146c488445b8566143448b90e3030e06140c0874b0b3a03b44a489270bc2116c1a781e5082614cc45b820712f514ce46688f3129d116e22c845b025e01440a787070a661be478685791e0d14ce45b896912aa14461dd8d188a1b178428688dd119a23b428888e311d217842fc85150c2e211c42788d11ee203343f981ed11b1144683e82071121143622c845d102a238c32986ab09c2243440888d11056479c46588ec89eb1d643a842b381ee0acc49289b509ea23d407b82b3130a10742f880f70a86) (q (ReplayFast.packedGroup 6 0x23f4355851b0bbe101c3f986fb110a221c3e587bb06860bec3d24343938e0e741a183011afe3b4c05a85638f661c1a1a1c9fb14060c742f88563068523f620785df062e03348f389c7069e0e7409785331466346451240678e4223bc47e86c50bf6253c515851b12c228243578067080a218c43487b7105e35fc6c480b50f66296a4b0d1e714b627d46c492292489253e36285df0a361aac1b8894f13f2101c7ba830513c1253e355851b081e177c8f38533144a253c4f74955860a1b9a4a7c407060a3dd2496c6fb1e950a4610180550856253c4968291156a25843498a77060a256435f892112a925861018055129e24b41488ab5075e107c2ef8aa9063a257c35f8921151609c420287bd016a0d3c3d9812f15b21c1c37e85c9988e17223dec51b0fca1ef46bf495f8856257618b82c685231c8447786c511fa146c2ef8aa912a62484545806710c621a4319882f0fca185c05a85c30f660a4456c495395520c5c8f38ad90e0e29dc37e83051d7a3b142588ecc929f0154101840f0856253c4a985430d261aac4ad830512b21afc4aa85331561255611e83ab12a925662078317019a45c44e3834f0cfe0d5c09f820b12b21e0a4adc53314e1256618280930fa9255673c8e9b089a39b24a9c40f0bbe10ac28d86ab0a66254c4aa8d7906023e4a4aaca7d150a29ec1d785f1063a1bec8ed906892a70c5c06691e7138e0d3c5588aa3073a25124a7c72111de23f447786c50406103c2ef851b0d5614cc1b8894f150a254629685f10f660e54927494fa3ce240c538888710ca491229dcce10a7640ba4a6c30104e2108c26286cb1c451f962ef882f0fca381a4a5d22123ce42fa4a3c45b152525160978d18928714545694941881e033401291cb069d202630588a723dd007e404801e927f09c4180919a927329b4366c3050d9924ce28c8ac2925b16844ef492ba10a0792164c84d1f8a22ca163c3d3138d0b1616282c91a460b1c68f46a58d4a133247ec42b078e23f407489298d1e44ea492c6e712471aac3578a0892431aac3578a8a8d4b1a941fd42c59d763a141628d26900310042018b528e33145c38c40b38f0602ca05cc66f0171161e2c3880091b31b7446c435d86ba459a2e0c3cd0b81212621c88488a9b10942a645938b2624a248ecc6f04ee109c188840d220d184e21b8f8085131cdc144429788020a5a2bbc6030aed0b2e1d782ca8657106c20e8a9080ab247402a8921040e08144ea4055923a01544908613040e28440aa8a2108362934307837505fe0cac4ff49218a36015248fc8a50406146c55b491d80aa240628c851b17f9229651c85151475228635591d483db03340f6478f8bf217ec55c47698bbe177452347198d96019e357806689bf10044c6405580aa081410384df13aa275c4e689df08fe27648f385431396273c1da84628a97182c29681ff1f6603c407f89268a171c1c78186fb0df2289226fd0e30302182c21b91730e9601541038fa70c1e0554076859d113e0f4449384df0656142c5228a47144217e44c0450b8a1635e42318889142a284c417852a8657438c0c0860b086e05547d384150eb20caa285ca0108fe280a26fc7070c1e28ac52d86fd24c1118e201846288ff41647df852a88af1fc4837437188120c0443541ff8be2182c1b880c7120106162028271098a38843c788190f92203c19f828b051a38120aac60b08ae055406380bd129208740fd41558c16115c0a783eb043a25240ff40559142183c3ac8055040605545ee8ab7180a438c1d785a121f21d2c0c081850e1e25242ce8873029e2ed20aac20302aa2b0455c85a10bf2211c235ca7f082a479c2998aba82ab182c21b901d21f21d2c8719173115a15ec07681810afa08742ec859d0be229940a788930e0e1c620a7c413029e0792033c3010dc501562b38a39141e22945168a3b0bbe107c26285f908d6290c39b80670bf213142ef901d0e96438c36280d901da143c10e88190ed23dc442987f31af2185c50f89fd14ca055411780c9012e11fc02a446b8c1e1d62033c9d303b6038c48e8a65147a185c42386f9109a213c4fe87951f8a18cc7b880cd082a07d4285902f03ca019c097846b09be152a48ec737083e479c2a189fd143e09c46bc84092075232e1388841860238821fbc203156d07fe0ff83f710822402441c8831d5e39f41308ca89107220c13588ca86ab10941aa458780fa1ddc1c18586921b243436a475384c23a52195c75106561d4a3c7c5f90f1d244e3c182b6922319ac1b4490d84f6420a17bd00905ed241e4818aa9120b1bf456c49038fe640bc37c8aa291fb1c840c548fb80fa20040be88ce91f316848f948f58b9a42ea479cde500fa12fa478c3f9025a1e0a45bd0f5116d23be304915891db12fc25c8667207923a6333904291c710a48588fa707a6113a45bc8b70da9238654c8e41151923365e187f3184522fe45f8ec0916b22d4906826b1199120624082268f2318dc3c848dd9d6e3cb446cc6d91e5d089e11382ba91a317842ef8a4c919b097c63f48cb84be3222463c2bd0cde0ada059c02b017e02ca460c5cf219522ee3488685097d22de13d82bc811b09dc04648b5993e39d41308ea28f9b18dc2414719913e0f44779432b8e3222bc195914b0f9922ce2fc8c8291630af415d804f0f0522be31b863b0c720cac81248ad8d42) (ReplayFast.packedGroup 6 0x80c2ef80cd03ca005455e8abb158217dc294851b0c2e213c7b88e1d07be258245fc5c700aa183c8f3920911261c1c2dc87591e89171e10180550c1e10ac2e388e10a8643942dc8543081a0c5c1a18925019a257c1a78357044e082c31b8251117e256c53b48e18406103414285df124a479c28d894b12ce17dc30b884f0c663dc44818ad912a22aa22e3c5c7062e07ca2e3c2030b8d215628d877f2381171e206842b00aa0c5c2e380cd12be479c1a790e511c2438c00a838702ce21544868637044d23868f3840d0bbe259c2fb8d1323ce171c47089031286254a481c5df0d56240a4b3cadd0a662b524b2d0e30e96436c0d381e492c7467486f492b819a105487191e721b624aa4b0c9bb098a2ae24afc317138d256631f90e292a31bf48e8494f819a10548b881e5123204fc3c190d091f323e4593494587fe0c2411191a907d20cfa2bac15f0e2a15d23d3c7a710a50a561858294924b10a4066862f062e0d3c2e689c722e63fd40fe48f99af22ea2452cb551af230ca349c0f5222e269a235cc0d1af22d0a0c2cd791c822cd202ac18508d61a4c51c8055040a0d344ea48a38bf2228a349c2070d251af6296924e8d2711ac0c2805504060d3455b446b830a11ac02a85c913fe3184526923f0d5a221c4328ed513d511ae02a8203030a0d342e48a81159648fc356888710ca29b44998ed4830b061430586c100a90d1e34f86bc830b0d1c2358c61030a015430789d313be1d642018e550d8a1b4443588e3061a272a1a3c18508d6277c0c2846b068e272c357851b247e221c4328ed513910d1e2e48054830b015421a820508d606144528205148618242fd85df0c1e1d644928751105227f41a38846830b11ac02a85c90bf6248c2078c610d2606144a2859b14b648fc44388651daa23e24a2c5df108e185c429893990ca24b676a89f4924b10548f385331479226618582231bf50d1e1028a43145a29942f88543068e287c44c8944923b27f43578ed513d1241e4fe89e102ee27e247ec42d20c111ae103846a91c7105406683131f3e1ae4465c41504ee033446347c384ee0092235c7c3040611ac2d085df123e232a235c46b109d232e3c7861688d73dc45608d7908d5210607780f300552026560884714fd1fce23083b7213d1f0e10180550d261fcc85f8427062a17244e3840f0bbe146c49087c30bf2131430b884f101e139405a834f0cfe09f432380f30126043a3f9c05504061fcc21383150d2617244e3839d081e42fc2ef851b12421f0c2fc8617109e1f247b88903120e2ad45548ad915160c7420291d28d27150c34947f380aa0c542e481f3081e177c4778951217e146c49087c30bf2185c42787b70f923dc4481890714ee2aa471a8a8a8f872b4c3dec53315991e9e4328ed48e4f146c3578ed48d270c5421389c70a5a17c43d983ed249e02f470c80f31a1e0bca2e4c31504ee0d0c4a045c7862a07cc13b89408a23116c55043ed881e1ecc83f859c8687033448e40678a36211a02ac06700aa10ac304834322e607f47d38155101206042ce834f025e0fb45268a2f14421bec68a43ed80aa10ac304834322e607f40c0859d069e04bc7d3840f02aa43643de80d91012229c03385a107da2e5c5f78c1d16a6107c2fc86cb0a320c0484a8617105e1f0a1f6c5a107da14445bc83a116d514462888bc1165e0afe3658301057d144637c83a107761e9c3938be716760fa41f185c70b861b2c28c884087db2fa42888bc2868701540338343142229342e489ff0d5a102491f88870f7635fc05a87b307da291a2e4c05511a2019c5268a1108560c5c06691e7138e0d3c523839d025e1be42cd85c9145e3124510869312b227aa2e4c1f324c628821f6c59b148a318436689ea8687019c1018a911596168456189331271061650185331411019e02a842b0c12019c8b981fd1f4e06040c2840f02aa229c1a1859d069e1ef409785c916562e045cf8b7507da2e922e4c5a10fe6116c2998b98830b01540338fa721b210ac30481fd030203648b9840f02aa229c2ce834f025e1ef42e48c6111fa28ac5048a3714aa0c741d181848b9301540338fa721b21824215917303fa060420781550b3a1ef435f834f025e229c38380d90bbe232c28d82c90d5e16842e485f90e3248a430b45c984e22f446178bf50776101418e86fd083e17220c2c41f0bf21b2c0c242c996b22d7c36582c90a550fb61d786fd0a56101418e83ed109d232e02a80671f4e1824215917303fa060420781550b3a1ef41a7812f114e146c35587f306023e4c91f47f38bbe14cc599851116791ef618b88e28987146c20f85f9098a1b2c465406780aa019c26183439436146c2078533142a14b42f8854323ce1ecc9278a0b068627da261c2031532146c2078533152a14b42f8854323ce1ecc9278a8d14f20d0e05a84c312590a4635787bc80cf0a442ef8055081e019c4ef86ab0a6627642a191e70f66273c4e580b50df609c4180918680cf0154148842b0bf6019c1a185430d261fcc52d89f50a360c146c48959245224923f9c543081e1fcc28d88fd8d5614cc50189ef247e3dcc4aa47f38a86103c18b80cd138e0d3c1ab820b0a6628cc81889ee8687015414880670bf610ac1a1851b12be28244a68a548687103c35588fd0d7e14cc1a18a2513f21ecc204923f016a362a1a1c40f0a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c57642178e6a15b43974215842a085c003436187a61152004c36106760022373c52910b51b8e29488d68d3b17f482c8fbd1a85184e18483bf087d170e20d83748b2f40d43f387bf0fa6184a231c5fd1d310d8600487c106c10fde0ed85ff0b2214a448143d98df640a4725829686c300241fb833d0b86118c51c89fd141e0f6419e8a0f0e960d8451d446380120fdc2e1846313fe0cf4508841b0d5a0c342cb446380120fdc2e18009067a118c4fb87ef1401118e3a580f100120cf42f6891108c6282c3c589e288c71fbc23183b51445170e52685c3148519262fe84c50a2e3ec22e1c33d1412286c186841b14aa1b2c38c88610b7f1efc2b8c74b01b242521fbc3f7001215c451c89ff13aa1ab4186841d0b2f3e2451084130a86047c52380b520b20a5c1df89ea8ae30fdc2cb83f7001215c44e586050bda179c45088870f7622144158525215a1c344ed89d90df23e5c0978e3720ce02d46ba89ce8ae310742f685e71142222c3f8888710261afc49185711402351405a81eb0826241a2b8c41d0bce228444587f1110e21941868e510ae2144c37345718bda422c2f388a1110e204c1ba83bf0b6215c4209811f016a35144f6457194461c1c51285170df23cd21fbca4d0012290c4ef83f7082628ac504830d0802107449183b514aa10fc28b89390fd9139e0858ed687ef277c08f80b50bda07a4504841d1246295428b83f71456150c52d85e31a8a203c431892c87ef04bc1868401076a10fc3f487b70f9225144fa43d9860e0c044fe4389831e368a167c0b509cd002600483890b9200241c48a4b1432294c53086cb0a2e22fc355831710d61b8c1ee83d9080e218451487bf03e60b3a1c4ca0714c2102452586af1c3a23e444342cf93e60b3c51a436181b2145c2df431b8a2e18044a6400986c20c6c1898415019a18bc0f28f9f11c61734324869d06261f0c2e1884b201a0e240044361948228641838a4b14c2100c2b88a528637290418d89b713ba10745038a4b0d5e294c28b8a4113e644bc76a911f1ca10c6e50c8a0714960c6c4ee8a4108360c34138874b14a603643658f790e310c6e52581db1432281c5208271083610041868a6107ee1d6439b90730bce1624231887f110a001c5148221073a44cc415831b0826150c1b083631052296409786f71f2e2972488c41320ce04fc2ce81ea921b0c4c7cf48fd848a1d5247cc86514a6145c76a89f291c30f5c47e83d4919b130434384b888c311841dc909e917f0c144f94809844e0fe448845c3882a02322cbc9fd1af2221c4328a3b0a2e24721fbca61115629021ccc5490732059c02a82070b2e0fdc6028c0117ba150c1648715075e2ffc8f48b408b2f080c2a4839902ce015421585430b2e17dc2e1860d0592438c360917321e6436c46186471199170e2e18aad15962b1438a83af1f2a21dc3e746cd917e0a0a2cbcc270b42080c563860d0d822e4c60d85190d9a2c2a2a4c39902ce01542a484370c1a24ac87186c122e643cc86d8191002a04a410388090b2e059c02a88cd113e2ed45ee8c0510e71c5443948cd886e103c1a783fb104b0a0c61889629013309c5f58bc518020e844538c1e8b87057c0ae8aac8733170c42985c321c605fc3a589490c1a10c48b9859d00aa059c103821b11c20d3c0218ff9025e47bc30785a10b720e644278871101217dc30b85131f4520265e2880907761cd21ccd1ef0c663dc41cc88cd0a5225444128d8287330e6461348e1980230145da859317fd214e87189190e9605fc2ce814f1291209637c8bc890131cf461345c382ce170c1fbc20707ed170e2a4843102ce015430783c70406150c565895f0b4216e453686bf15020f0c3568ef08a93059c02a820704062b1c54f8ab714da2b2c2c98ac523ce1ecc54080b509db1ab491f90990529139603883f92255134620784ec8487057c0ae8aaa8437246449a80ed0486249c10d83f1018e167431f853088d7134491d43df959e116c56e42c9882a03344b2420f861e2b920b3c20702cd061680486d50d1e062a075c3c701d5059e02a83df0a92059c0c285970bee1d2c06c85df0c1e240430b884d109e3f147b8846b11661b1483d41858c1a10dc8b9874b0bbe183c5a38c1701da1acc6bc8c09110e131428a845b1026139410780b5124d059e02a81850d7e183c30688a70b7210dc8b9874b136e03b40b38647069e031c4ac88b9117e20920b3c9b70c1a229c871874b086e146c2cb80d905921abc794810501fe271c761834f19ea0a2c0b38e4485930b242fb85970bbe185c4278f7109a6470459941858b421d2c07689b700aa183421b91730c1e229c35f85b90a360614323834f01fe03ec6b381ab1965061628d85df0e0e061430b85f916aa30cc61586b3048d061642788531ee221940c288a511f21c645b1454980aa080c1ef8549157a165c2fb891f1011152610180550a92165c2e18543081617dc47088558a362152481cd050ef5238654585331509170e02a85490bee165c10185c30a36165c2fb820310ab177c30b884710a6219435786359daa29da2e1c5df1516215453d45498406103c2a4854312cd15261018a870d5e146c56e8d79110a222441585a1105e177c30b87e50b8602d41a787b3025e2b5431a8548917f0ba44b142c985922caa2e3ced515dd0f7e2e388bf00aa150c90491710822) (ReplayFast.packedGroup 6 0x18343608318801b138418b83150d7e47340138799046613ec0838101021a003414184af0a62473435f8ce3000a387c26d8b5118521e2c5e3400d89f640dc87888ef0a620032141cef51c9e096c748423389c20c5c11981a5004e1afc8e68315245e4014344807d04a244ec00c836d0a0a112c88286390cca199c141869b00060f4c2b18269199232c44338c648ac73bf477388671b550f4e7078c751c5a361c70f81b50e9908ce01384e1062e473435f831505f60f4c17b8235046618dc007825309f33bd4748826319850f4e8e686bf163a2b9c57a8b0d14ea2bb439b91c10812179c0ed827108461bec43f8589000e461c19780b50ac63bf217bce4f1dea09a4661402789c20c5c8e686bf08560c542268531004e06941e98101021a003471882f70c7245aa1e9c42b18ea45ac31d86370c721b5427c8e310e460e1c1e58d87033e0022013c4e1062e0c5422685310f32111c8e686bf004e13ec0838101021a003441483d28a631e64108857f04460b5c5b28b51165214c401d8b568aff2f1c45f8aa687a70f4c0e4834e804f10ac01387dd0afe08d411986370c72004436a8283211a13e23eec77706ee13e43519064804f457c0138e4f046a08cc31d86390022004c4d6479995ce2c3453a8aed06362c42300c7990c0115c60398ff720a1138609081970ae213843ac83d71e021e5c3558ac90402300a3cccb1d0d562c32324c121032e15c48e684e10eb20f5c78044e18c92138458247979832080456f476d8a7a0b5c10091df16910b5e16b8a888ddb2a2416b8aa68d2700447f845718ae219767e781208ca3025c049802a8ae304843c881970ae119261db83bd1779180658e8b0515ea2c34576841b08060ecc48e45718eb231448368efa8a632a2459480e316ad143619c8f0288e303f43a5445588aa2e2c1828b04864f065c19343f58a5211c468341fb8136074209ec5ad0b9e17340fe81fb07ea03c44a4865102590386194813d0a61036e07080db0a1914f65de8201154d149e18482ff15d913861d98af487b70ee41ed446395ea0c7457f4433813616d40ec43f787ee06d40d08c6687ef329c0cf8dac83170f1c191920b0d2e4414342818a87d7167c7194137860204da1eec5210b6a435a1edcea7034a37ba1cfc3db0ed90c9e2cc87e285af088c53a42d18136148408840f7814603da14ac6cb0ae109061da90d283270fe41938af082eb07442bd81d8824300240908193159209040ba88d68483064c56489b718062d448e68193159230a45ca827108360c343a590e3227203c40b68bed04822f1c2ce8e24832730a40c9885f052a337c5e34295980610745ca83070c5e176c1ba427587921cba0c9cc0318522d4420e830d239a064c5f68275178e300c20e8c2908060ea48a68ce684eb0c34201839f1f3a10fc61087e91e261edc05a829516190906201839f066a3d020c9cc03185210745a8875920e62f1c1e48192847f088c7064175862609dc0ba40b3819a25241f58173016507d60a181e682ef05e40e84121801205dc1fb8c1918162c14090885f171504864c186cb08660c1401d8abf122e44e460a8be30bfa08f416b403b860a1b2c28b84c50d56179c39b81db0c02108c6418e211032207c1ee827304ea203c7b8875b0f321f146a28ce10fba07d4168803b0cba1bb4090823f04821432219c0d901c61d2c55f43f787ee10cc5f189b7157e076c5a48c190812179c39b86af0e7e302c43f8887098a145c30087df1026351427080b51c4a3c4c5de8bb118220ce429e8c48886726dc55f81db181613145a48c190812179c39b86af0eb220a439f8c1510fe221c23188131822351405a8f1287ef2d245c58271060210cc5f1841f07ee2afc48b874b182a03643248c0a87ef2d241fb8b8a88672d245c59139157e0fde18d8c0a82ef002429383f710be05da16bc2d105ae1e5a0bbc6ab02ee241c8f38cdf0e0e0ce43ac83cf1e0505de3558bab163a106c31791e7082a337c06685db18762f6c0f28177025e1fa43198759105249e461e417582ea10cc34948d78eb2235a1fbc3f710bf09dc18987ae87ef11543ac88d707ee2b7c54b8a750806179c20d83bf19cd0fde3ac8455083a0fdc898885f080624762f38ce690bf107442f43f7883a1154414885f0e6e100c2f38e1d19ce22144438889076a20ac4328cdf07ee2bd44aa8b7287ef479c66f8bd506720fdc5ec485f97562c7448e87ed10ca217c61a491d82ee337c5ed486183ca04bc624443d887a3b5a293c0090a4e218221ec43d1e01241e5fd83a51639240e048802a8ef7145c670472f86464692293c9b7239a1afc3ac8c4d189e240c2f391d5110e2224445881310ca1fc4397841d120e247459f8b571fce0ea4262851719c235143bd8469016a149c72d8e2516ba2cdc29e8cfc923b44c4728472f95122b4428b872e920f1d6441491cd0d7e240c2f391d511161fc44438813111221fc2018c4f189a10744838b571fce2d84262851719c21dec23184690a4e396c5ae49079ca20e741da81930c262bd2481cb6515be30d4200841d0a2e2c74309911f1da921868e686bf10c123e605a8e2490c31d6443048d78c1a10dc7b24193a0ee0c8c7c28145082644dc0c948bf966e2dcc18d8bce90c30c6422a8ed690b7038c3cb40e988623fec07489290ea91cbe76a8a748adb0ed48374455861e)) (q (ReplayFast.packedGroup 6 0x134a270c0e3102a0152269c2710602184491f44c38b1a4952253c16713b50bf61cc8a48859b09c417e82cc80d70454035811889030e644ed40e380e2038c10382050902276c83b836b08262b54563853315b9038e2408abd040628fc83b836b0826303c6008533182d00ee071803a8903104c547805508f716bc2af445f957614cc55b445b81a20aea223c399147d10ce28c8ab883f305340388a8d040a2da440a8b6b03f242e45b7840f0a662dd21f4c09b0c7905360fc8071088e116c66590b9029a11ec592414d829a17ec1e6840b0bc220540a2834f0856271c08392130b1a48fc444882f0c2e0fa42998519171d053622f83cd09022a540a684328903166c40a8947152111ee205836b0a662c8a22fcccb14f1116e22381f900e2116c102907706d62a54548847f1525116e2098543151e337c4548b831642116c5c2444783f2111c40a814521720d3c66f8b97174a02d4595859b0a361abc3f288690b8d111e0388a99040a2e321f4c51b172107e60fc8a0b00e2080c54641f983f20f4c2058543102a285450d853314210f4e40a839886e30f1c304872101d10a8e351877c83f301c400e81f9073208144e6414b85460a8414e407187a6438c3a580ed0b5a0dc4038813d16d242c45b8913916ce1c540ac859516da17e428c8b750bc2185c4268851103a1d9c6a1872d16de1bdc0a585b5094d0f4e03883e914160f4c038837107d220545b443e9803a01541cc8a111436285c63084d30a8628521e9c16716d507e65078167170501c61b88071086e18340fc891722721d2c8719173031203b40b685ad012a111c22f83d3062e103405f844f02c2071c25e805309010f4e3a580d92272245c1e983e917922ecc2618b3887d314642fc85e1057e2cbc1f48b3488bf1d2c06c9139122e2eec5d68bb7176a17dc20f86cb1906207c3e2844b01662cb2225c3010f39111e2de81f88717183421b874b0a420cfe19f847b203612ea0fcc0710e9603640fc838b00aa17842a48a23066a289c5108c6107d31b2c459859511ed07e640a807106e207e47b583e883f3287c0b38bb48283086c462814103f2458408843e9965a2efc15f8bb683bf10a44e34071827a01c20c4c1890d1a437a038c1df02aa01c418b81f305910586306843702c20fa486f407183be0554208860f0eb201c20efc15503bd0fa67f190c480e310dc80e90f920121a2c13d807086f3116c51d43658be641a41b281ea86e30dc41bc84370c1a111c48b90e322e62dc45b6816d0b7a02cc2ce83e916d5111e1b88379040e282a1f4cb75163e3c4c22d858f16dd0de621c860f11ae0dc41f4854914420de41c543e98c1a0dc421c860f1c8e24c42f990e30eb20fa4091901d21f21a2c05191630da90fa621c860f0eb20fa2198c3a9066110ee51291e713f10fa621c81ff1f4e227c1e882070a1628aa1e9d0e302da10dc3069173122e2f045e680b30b3a146c2fb8bd116623c4c423858f179502ce244862f0ca604e42e880b287172f240b38a2a86f31fbc5114371827a007402a84370872183c3ac901d21f21a2c1b8801d00aa077a1b8c41109c9077e3a580ed0c1a10dc8b988530c8e183421b917321c6436c461874b0826150c87681df0ce50cfe29080f11292030438d43358bee117a09ecf851c4a031c05e813c86631c547cc432f8efe2282174c0490086043a0efc1df0d9a0fea16bc42906f20e1c22483fb05d2437a09bc405084604da14dc815046a1afc6fd429588461eb2144c9bf0fb2471a141c0dd05e1061e2028de1030d08d62079120843f02540e48578804f4614149400d804e20540064183a1ea18dc7d740278506009c5de8c1916921e2c58240278506060c4db802717b62cdc0c1840316e6106c0068bcf17b61ab417d89310e962f5406c85e50f3a220439f41838482009c00681831ed62cda0c1c2fb004e2a9c20e8bdb080600343568ce70bca2f5483e853d1451009e1da800d1ed6060c4db802716ca060c1ff82fb1756106c81a87e70f7e0a5461a4183801a3dac0138b6515be107417d83ff087e2c7411187e90f92060c3cb8a608307060c0064027801a3dac0138234826f09c43568737043e0cbc1448136846b00347b5823485073dac0064235801a0bec14182411f3a391c11a8a8916ba08040a38a0685070ffc1f283e30876107454482d70d5a0a4c3dc87cb067e04bc7234235801a17cc17d83ff087e1fa43e487b71f3a1ab411a83e9066908d61ff80cf03ce04bc19f8945162a41f43b689f283ff23140ff421f8e6e1ed41988187a3320a4a0c1ce4720fa04bc19c834882530cd43f441219cba1134707410d87e242ca080cca503563582006c101001a087c871810d062e26dc35f91cd0e9604a409081a509d248ba094cb1d15ce2c345768b110d96145c1b8412189f20bdc89d863704690436006810d20f6438c32483130c1a10dc7f1913b05f604843009141001a087c08090e3086e0e2c3a1829b126d043617d800d0242192418986010202438c08681830252153c43e90de82530034871821f0202048432482fb062618040868183030e08cc21b920323620a6c1c590df0d1a12ea086c313043e438c21b885d24060a6c094838b0b95040608083170cb9040600690e302020432119c1050e9504368a08121032e1bca080d0e3086e1134223874b21f240741748cf2804f) (ReplayFast.packedGroup 6 0x5366bc888b0fe205c40be817b14d20f3c2ce8f130e0e07545388ab1083205320eacd79110a1f2c37c80e10afe16bc779413387be043403f82d102e601ec30783e3026602460a385a90a5a3d9c86681d503a60fc405e8091043d0f8e0b983df021a01fc168807b0c1e05c40bd859d1e2604ce56c870702650f7e086807f02e601ec5338aa91af2222c3f8860f029a105c20c8a9b0c121c8427a434199ce0f942c4410d80fe0b440b9807b040a04340fdc1470b523d8c866804d017a171446a410d95962a7c56285cb110a1f2c53680e18e021004184822307620d041f18f9c80ff0b440b9807f028e038408690cd016a081456e91f11af2221c4098e05159d0436102807b02e6038403f8147219a04342fb85df05a2183c35f875903f6077628d8464821b2aa42ca851081c30b440b980e1040a2b1a070c2d102e601ec0708205065647f454f8acb05fe2a42070c07f00f605cc1688205028e47f454f8acb0b2a134c48d8aad0e1e3d9c86680e102f21674125810c80ff081403d817305a2184c8bc83df0a3601ec0b982d100fe1c1c2fb860f108e2b64099c6fd0d7e1d643578f5c80ff1c1c2fb86e5032e2aa455187370b961be4423852910fe2214445882b0fe21b9c4bc8545013600f41f381dd187e0534099807f0001184e54f8ac5158e17dc8bc8acb126644d2308c419244d172e6bc8e670d9e2a7a1f4caa9044629da168c2d1019e0c641f442d19c8e04e406a80cf10820b422e0c51b169903860b780e08b5b0c741d187d687c317e41f044338f1e10cc30b439b88620e6a2bcc69105c105ce871816d0e9625240a184370c1a45cc2ce834f02e6183c46b455f9a2e36220fac6170d3249e20b9c6c1134e03d42e685d502e605b42ce889b03ea00aa273c6fd09cd14ae3df844a89a7165426944fb8b1e14542628617109a3f1440e850f22a23eb2273c3a3238d134e1d1887288f7163c3a742ff85fe0dd2199c0a306650be62c7913480f701ec2ee85df05f200741cc8543148d0be68a6807b85f2007402a839900f611ec4e589db090227542fb84c38c02272223dc2f9065a26dc0b142f985f20cb41bcc9b700e10d9e23f8a8285f301ec2a18e2505f209d41b586bf016a150c209811d00f605241b38ab71596193c5568ac5061a15441d486ad052d0d9e3078759016a07ec6bc86b31112146c3f241fb958207ec357830d09ce3ce217cc58d0abe45e20fdc51b1595065655e8ac702ce2b720a4c1fb151502660a4809903b105362008612823b0cb408e8163136e05320bac30b09f5030606280c0829b0474205807b0a8620541cc8354823b0cb408e8d8500e104760a2834f016a0dac2a18195081601ec196811d029a134c0fd411d9f0a17342e78145069e0dac2a183cd081610e4213906b023a1cbc17d83f903f6102417c83670b1a18548bc91ed0b8221ac87e86c502e90be62fc87bd114505d680682f901f605d21b3c0670b5907ee54285331501065609e8145069e02d41b583cd00f62a2c56584c31242146c3f288690c6901ee101820500f606544fe8a43003a150c02a8379147106562fd820500f606542a1801d08f647fc0fd8b4500ce2ffa0fdc2050a8601ec00e85fb032a11ec8ff84130b96240420490b50c2d065603d820504ea2f94102801d180a150c60981951a0e3eec428852b1819065623d8c1680f7080c2fd832d0c1e102c03d81630a860c5440a86bf00aa43942dc80e3032a1ab40338ec3061627aa0cac9ff0a66280a071ca0913ea1804526407b8856102c0f7832d079a3e946c280e30ace150c0a2834f0e5e04740fd8367018e041c0858325032a15e403d919f09750de690483788c031abc28d87a70c2d07ee1e681fa8b9714cc5a045c78bc217745af45ad9b0a2ada2c2c59b15f915fe2cd8a7086cf05a43b083668af3465411b8f268ac73adc1358cb4857b166c5ff41938b362d12046c43522861044046841104ee0c4c06880c507a60af446381930055120602a85950901153e5248a5f1af228122a4c9d90b1e276a13ec5e10bba296a077c42d04961ada062c27d01de0312060c5210ca2045c08c80f30181064e07981928a7b1b4c38e85f48a6340e472b450b8d563512282cf531e4615bc6e844e5998e1d4c768427f84fe0bd2270c5851171129e763888f1dbd0f4e189827708223f32197c07b0311058e071807102c50a5632381e482cf146c1974163894e059c0b1840b031607cc18b85670c1e20542a185b921ca1afc2fb829507a614cc0338a0287a727fc3568f3c852b1afc5048a4d0d5e3cf20b1c16707a6129c2b3818f0856102c40a85430ace439430785b9052a159c0b187151b963724880874520323702253c3d3040a059c00e8a390a8628f4209853314850f4e0b3801d0826150c1aac9d513b214cc4ef416787a6081c101801d02ce2ada14aca33146e14cc517410388160d52071c10301c607e403884a704060a5418b90bd0816150c40a8a57149214cc52f4295894e080c270836b1c4a02d4272851b085638947c285db028a0f342fd8fa5020e484c0e8858d02b2185c426884f0f2a3dc414a88a489cb2d3c2698c2689c3281440a8a4906362942253c815158e129c2708ccb150d138671284e515b9040e07184e1079a040c0a28e25017a031c2ce85c50122074227dcfa9247d025604a890289d31f840eb44e5816a))) (q (q (ReplayFast.packedGroup 6 0x48c0fc907a843305d452382f9149907e62ce8489082a22dc3c888b0839b106c17f419594aa13ec52d4173a26a211c501414d829a26dc099817523ce272c02a89db0bee27542ef848109850536099805502ea01c40b989d513b6177c2fb851b029905ce49e813300aa183c3a5860d086e03b407885f10436249c7cd839520f5053623289de80e3058c03889ce826704cc03f80d3881a0c5c10c8815019a337c0f280d3021e04e421589c7039a1ebc3c180771122089c10591ab057504ce1688173026607e42fd81db00fe033466f885f1fb618bc2ed841503ca0654097821f0a36053415e91c110fe22247e2882f10b620e430b42bd8a3617ec6068c13102e216a0a6c51b171a2e1c39b86ab2382053443f8887102614e45c2421f8c1e30145ff870108f630042d787590e0e0af47a241f985a205cc03f8fdb082a04cc22f8ac0832b2ed454e8bbf177207e45db86ab0bf6076c28d84c510b620644078f710a7626ea099c17305a201fc0668cdf10be3f6c20a81e505fa0814097862f0bb60cac1b283070c1e1d6428d836715a62b6482985f9043e04cc414819486cf0c1c2e14365952a14cc54c421f8a36087c2fc8ad3029a2b3210fc51b0c2e059c42c821f15690cae5658a9106560c1c1ba42fd840a2a7c55481f90fde2a8210fc7f1043d0b467b5807e82cf179c0b342cd8b3215d2164c055088d0a6e1dd83ea852310b43fe418b8816062a144c5e50dcd0a1e18b894084af02cc16442478df640a210fc3ff0c21085e02a82fc841b107c166420987fe15b20fdcc61001107d666f827483b303241e941d58ed200220e8c40f1c51064e2078364830f0c4c465417b86261f0a0bcc8d1001105de0fc8b7282c70cb40b14175832e0e620a4c84502ad04361ff8d4680ff01fc85c810d029201ec599807f0b8e2d7c40a86bf169a170435587070df6026c664823515c6396413387a4829305d40a485fb021a166c03f8815081e1bf40bb87170a66221412b8ae082ef1bf45a98ae90a36157c152417580fe2054207810d00f62cbc2998b38829301fc0868173081e20540a441718d5a2b2a0a6c831226904ce2ee85f703e9048627481d8821b01ec03f8133046a0f2c1ce8815021a1afc38381730b3605340ba844d02422c5c3568f5a8243088c3c58171024105d620288150d7e1c1c0ba857f162e16140ed87371c821ab437d8421063a21fc44282871da505d640a81770f1605c63578c22829b2f0c5eb8af30a3605d2099c10d0b1a01fc04d81d7081e38a440a807b0d7e1c1c0a6823502f21654099817d11f605c4356878b0df616141d18efc82e32c5c0b88c2282f31afc2c6870b0b2a2bcc5e988fb245d05c6357922e829b166c086413398721e2c589410d826601ec03f810d0e0e205435f814d0df61ab42d78f3e829b1afc20485e100f61c1c0b9870b0e7e221c432814d0bf6019c5e185af048d05365338727153d04ce03d817300fe04340998707102a1afc11a814d0bf605c437e85af1e7e392411186af161d05c68f78b170c02308a0a6cad915960fa437e86af1cb1051e08b87e1023104ce55485fb102a051c5e4410d80f61c1c0a685fb026604342ef806702f205c43008b1682f3019c2ef8601163505c62fd85df0a36185c4278633109a019c35781db080a133c35f807f00f614a40b883150c021bf45778c470a8a13541484171881e08340bb8171160105de111830b05350536099810d02e621542fb80e0826704340b9807b026617ec0a3c5df00ce180457b4133954a17dc0338aa8821b01fc40a807b026604345e28c270f162c2a086c07f102a01ec0a38707021a308c3c58b08821b01fc40a807b0dfa05c40a6899f0796043423d812f069e041c0bb410d821a2c3a0a6cbef0f162bea0a3c81523de2f245e1923f10fe221440e882b01361b9c683812f175e0d3c1e58176826701fc40a86bf087205cc0cb807b153e2b145658ac70e0211ec356812f04120d3c3cf80b50ee6026c27680010e0e3322086c3b90446384c0d28ef881c32b743c58a7280ff043403f80e1026616540fd8b46826701fc03d80e1165a2d2c7208889105e05cc53f85fb05a22d042ef8d10821b038403f82d1168205cc53f8b450bf601ec59681930a3644d45a540e180fe0b4403d860f02660534359810d03f61c1c44980e0821b05cc03f8133029a026c0868d79110e204c43f87d30d6601ec033858d23fe051c86681d3016a05e47028bdf15722edc4df8c08829b04cc03f82d100f6183c0bd8c0103f62ffc2cd814c82f7026c03d82d100fe05cc55b8bb50812134c5ee817b17fe051c86685b502f2074a0bdc5e10bf611942ca8e41110a1d9c43f881d0df6076c39b86e308f614a40978bfd09fa15cc0ac81d1073a085a0a6cbb50df61afc3ac86ad1e86449c7ae413380fe0b4403d860f029a05ec0fd88270d7e1d643578f430b5204ca0bdc07f05a230120b8c6fd07460a220a6c07b05a201fc602860f182e1afc3ac86af0b2a3d0c2da81338e0e224c7ae410d8bee17ec55e4091898a303203fc20500fe05cc0488a8705a22a0454581fb06ce2a12048c07f02e60b4454085df00f629ec2fb8a8b08ca1454541407f840a043403f817300f60f7c048813281c31afc3ac8f5c812335e444287cb0d66053404880e114e20ed437d83090446061a070cd79110a1f2c070847f14dd) (ReplayFast.packedGroup 6 0x224c0e28dd2802701540e08a4303d230642d88c1302f2149400987c1015e08cc0e686bf242e2efc44981311ae505e67238055183204bc0f485b10b1a1f0400e8b4b177e224c0bc407b80aa3064292807a84ab03b4197843702fe18fc328833e83d301540a88c188383015460c85b702a317b413e40ef81ba0bd2057c055183217b48458055183217b48568c1700f62b042db85b11486057405780ef0126037c58389110786224c3838150815f0154609807b158217fc60c81db0466391c5df88930e0e30140988d6d188202bc6b140ef80aa30642f690ad0b6216dc0e0880d003a07a430280ee83d301546028c190f82073435f8c450a2e3032077c055183217b400e8c05012216c460985e3082616dc009801b1f0642b460b852900f62b04521815d0bfe1f040ed875b07ea20d45f28d4301de1c3c03984310ec6045c3aa82d9063103be02a85291832350c166870f17ca181407784310ec630c43aa41c180aa01ec5608c171486057460c85ed1222421c0e08bbe815f178c235401380aa01ec5608c190bda0044009800f015e305c2ce87051c6e249c5df8143148609540ae81c191261c1c1dd815187ae36ba057c055183217b4301861f00aa16ac60c407b80aa306403d80af018e38da057c055183217b403d8011001e1c14097814302a201247b48b4b1826290c5df8893053621c43e48e2f160d01ee02a8c1900f6070460b8437211e1ec405785768383015403d8c191bea181c2b38437211e07f40e081a680f701546068c191bea181c2f68e37046607a414c8bbf07de42445f281fd014e056410e8c170bfa01ec2d88c1284fb01541048c18813f10d404f424185f6357c146828f19ad08ce2f69066843f17ac48a413783b604da10cc5b702c212fa10bc9b711ad035e2f580d6841314948454207840e2a8c37c8aa8840f1bec482420583e207ea101c055166e2d947ce8b5c83ff0154383850c83f7015437641f980aa09045de83b91609079e0f38b170df62bca0f3c6f90dfa2bda0eec5e71891030e329841503d20794061835e83ab01548df414d8b2205348c141cd96961abc60241a98d5a0f64857419595b21bf42c882d314ed05e61698b06821b0a5c725810c82eb16440a6905882e716440a6d04505110506138919a82671ab43558b40823b164414440e380aa302a03fc4151219019e0ff814080ab019c00e805480cf019c1bc813300ce01fc1028207139d01fe099806702e62a741018a1e80f71c546a1887709cd01c6093815680cf01c403381730c1e1174387914100e23904444882f00ce16842f08203040e05cc219407180ce081c0ba8197065a05cc307811d21c60eec498870711261d6487c86f31e05019e0b980671ed601ea033c17300fe01c402a8179040a038c4db80671c8e1bec72083b5025e043418489c881c708140b980e300fe1bec720888511161f2c3f88209029a015450b8e471f4e04bc8078a0c81c7178403f80e300cd05e602a807f00e205cc4fe86fb1c8222143e58e47025e38bc4f4407182e6183c038860d21c61b0402a814d0be61d6452f90f9203a43ac2be8fb882e7205402a416780da06320b1d0a10352079a0a6c379029a04cc0b1816709a628c20b3c56721c60cbc3a580ed00aa05fc0b3863e82c7058c0a641678ca20e2a0b1c5e10bee1464232414d8ace0154099860d102a3dac49886c114861d2c504827d240e295450d80d907c2106c295884c82832a3c1f78e47019e050208ec203040e2b02071c9cd039a274a038ca43040a277a033c9cb040a27f202ac13300aa05d40338a5f042e01ec207851b0a66295c2a191e70f66289c50280b50df63d2c2628a5080cf01ec03885fb02ea04cc0a6840f01c604740338a20823b04cc0ba8179023a01ea033c06714550536038807b0bf604cc0ba816301c62884515840f00cf165429980670875038e071813302ea29342ca86fb1c8222143b382a513d5038e099817502f201c42fd81dd026605d40bc80710bf6165428d861710a21d9c4fa80e3054a479c37e8a5a823b0d0c08e407b80e217ec0998175040a28e4164814d086a01ec4fe8a430b2a019a03dc13304ee033420a817b00f607941ae8a1e829b04cc0ba8071040a28e41648163141e287c03d89fd063628ea03dc133148604cc066841523ce079451e812f08f501c60ba8133029a0bec0b38317062a01c403d89d5139a272c4e48271044616244ef407b862e01ec099805502ea183c19a81fb02f208cc0ca90e50b721c1c07186fb1e55059e0a682fb02ea04cc0b3831300f626dc4ea89d3139627244e785df07fe1abc11183b10682277a0b3c14d05f604cc02a817500e207540b3813300aa05d43a590e3066a07ec06c815902e608645244173826605d40fd8173080e183c715907a83ab04cc0ba814d032a27544e989cd13be1fbc4eb41958e9611c407680f1124d05ce02a8175066a07540ca8a5e829b04cc0ba814d043e103c1aa89b7026605d40fd8055066a0754038874b21c60364078815921ca185c4278f7103f205cc2a741f983be12244928123070e07e486f421f826605d40a68055043e059e4ea89db13a615242fb816713bd087e4db814d026601540ba860f00e21d2c87180d901e2056410f8173140a285c52f82bf14a105ce0ba81fb00aa0cd40ea8219032a05cc2c78a15149e0afc501421f8912)) (q (ReplayFast.packedGroup 6 0xa061ef830709a909f6180830d03d109d6182830105e90956356840908320c341d38ce6849f3b6436e8f3a83932d8c2a88b5a830b114c1b0414f808203de07b833d030a053c0b68b86830b03dc04a833d0c0e00248548a14829f053c0b6c6071d05053e07b833d174a03dc0a7833d174216641e08b99030a2e442fe874b01b222ac0b688850d8a1d9c86f870f0e6506160a790e30e96181c21b91730a4606120a7c0f7012a0cf47d3814f0e96438c0e4824f16fa2e9412a807b172109562018419074e179c3558ce7061a23fc592424f8a9616920e4c33d01ee2e1c29285a4829f0cf40048909142903de0a780f70a4a072410cc5ed2159072604a833d142e2ea41e08403202d053e04a833d029e284c5cf859303920acc5b6414f8bfa03dc04a833d0c0e10dc3a590e322e603b40ac8525029e1b1486f870f043200247ca88350c661a745cb85ed0e0a178c4a88b748433438c303843722e61d2c2b38184829f1494871874b0c0e10dc8b98567012a0cf40a78185843e095432b8e46829f03642fe8537001206146418b97029e164c1598b6a830b05642fe853710363eec7ca870f21be028c45686070bda36046fa416d99063f9445540f78bda05b4303842f03fa05fc7d38537067a2e245c280f70a6a423c07685d9049e2e0c26688ad0d3e407400982190c3a0612127c42f211e181c0fe8fa70a4609520b6d0e3067a05b487c90eb0c4215ec8ce416d802605b419e8607086e2e148b982190c36244210cc33d0df20254507859f0a6e087c5c186ab0a2e149424e416d867a2ddc5b48013012a0cf41d08a0e812b18a419e89170e96438c19780ed02da02542928218839307245c241858d56179439b8529030a21fc38441c986622dea0c2c5fd0a2e131462187de829f2de45cb8b8306622e420a2c2c1073e21ba090c0fb0241041e18a831709da135420486ad001a0be400e85430d7e10cc08384e7028a0e7480b414585f2003418b84ed09aa1ab400e86bf020e139c02084e9081605140f2814f027e061423f83ab02b636ac8b68e1703910616006840b028a079409f812f05f20c5c27684d50d5a007435f810709ce0a3c2f3854308660bec2a6826f1af2162444282211056449437b8f570512093c3288281030a23ba127c18b05ed0516006831709da1354356801d051e179c05a8d79110e204c6a2827c820f0c5c71283cd028a09d408380c7049e072691780e509f1064e31b919082e307243744063924205c4540404185ae018c214860b03fa0604453917321b2064c7d3871f081e14cc35f834d02aa25242ce800d00820794027833321f60ce43838e591da63d5466486451d2d0b6e37c865885af10a403190b11f4e05544ae41df875e0b4a0c4cd570356325a0a4c4d508fe0e840bb40ad8c8e02b433f41438df20d52020c04300820d3a082c5910899040665c819f1b7903d608081b5035a317a031c4290e3e103c40a80f5043624642ca859b03ca07ac2e68f7d218607f40768105034e05fc32381df00c6013c2dc818905ae082c0a440f58e96050c49280f5018e02f44a4882505b5050e214840f03ca07ac2e690c303fa03b400b814321b5166e214871f081e24642ca81e503d617347be90c303fa03b40d386470086003408c4595818e02f44ac42db8852103c3138429081e173416d906888d7146423583ad05a1163e0cb851c8b0b0c240ae82d88aff145c15f4151886a09dc7b580cd082a054488a457d8a661afc75c457785a20c3417a452d8a02134a0ffc7590a5a07fa2bac8d911ba1b6c7a345738d560a3a2b6cde704c231ca2afc40319cd153e35683348a931bec1c54547840213a202ac0552259118e02a846288ab015422a452780aa149a006c0550019151602a912880130154004453b80aa2b6a19cc055067114e602a911a8a6701548e6452d80aa2ec2295c05522f5147602a912e8a370154888451980aa44c228ac05522a5144602a91088a1b01545fc44fd80aa277227dc055125d13d602a8a0689db015459444e980aa2a5a273c0551431135602a8baa89a7015428e44c380aa30a2240c0550b4511fe02a8b7e88f701545f6446b80aa2f8a232c05517f5117e02a8c2088bb015456b444d80aa2962223c05517ed10ee02a8c10886701545d1441f80aa30ea20bc05516c10ffe02a8c2487eb015461e43f180aa2b221f5c05515650f9e02a8aa687cb015455f43e380aa29021f0c05513050f7e02a8c1887b3015460143d380aa2cda1ccc055178d0e2e02a8a2886f301545ec436780aa2ef21b2c05517b50d7e02a8a6086bb015459f435580aa2d921a1c05515110d0602a8b56867f01545a8433580aa2d22195c05516b90c2602a89f285ff015458c42fd80aa2bd217cc05515d90bd602a8ae685b3015453a42d380aa2bfa168c05516090b3e02a8b1c859b015458a42c980aa2c3215fc05518690af602a8c2c854b01545f9429b80aa2c42147c05517290a2602a8ba684fb01545ce41e980aa2e2a0e6c05514a5071602a8ad0838301545e7417980aa2b7a007c00f003649ca0a8c27723923e7a057c3d51dd1024638e91568027015460c80130b56054203dc5ab1215004e02a8013025e07045218c1703d230642d88c1300f62b040bc8c050bc60574294858d0a4a17b43e080af039a1afc2348cdb0a8e20b440981c5082607ac04882ce838b) (ReplayFast.packedGroup 6 0x2fa177cfe905dd05060208140865f148c197424588620912007c415001d11fe2f3850a88b7065c3f94067a0fa019a055c301015503de07b80f088b30c4c22d407f819a01fa012c3130049053e0a780f0826f0c0409b440f8bda38dc0218f8286930d2428d840f11161fc421f8445861e15da09ec13d02ed103e45585330b4e117a0c0c18106bd0c66189831888070b6406984fd02f20f0c2a1845d0df2167c2f286590d563dac1f843eb8d4a176215fc31b057d08d62ba823511b90f863f08c5887bf001464f82671d450ba603691611c7a0632064c0730f05013e189804f01920ba21edc1ab035e33021e5c3cb036e068c63343cb9b8a067c66043bd9dee3ba436d8ea6817f02fc489434d869a13021dbc6950d1212ea1d9c021003603e2064c31301923fcc34943b187863bea1d6cc9904ba39ba1d3c4dd1dc10e5e65c81ab1ad50d9e0c483670dae32441c6c1ab1aa50d9e64c81ab1ab10d960c7853b1b990bbe31582e105dd07760ee84d4868b12bc241831d819e04620b2c16505750a7e14f83c3077e0eb4516429f871a4812140c29f05020f8a18ac3ab19d6136467641458b3e0512149c6ad025105061a1854308ba05042748107084e271c7d2839d09fa468c0bc414186860a4c1f5817905b20c042a1845d081217941d686f9202e050447c84fc85270c8c1e3834304e20c042a1845d081e20540bc83f10a72179414988630e320712188c3c3202d0b2e7c68e70853f0a7c1de83b706cd0a7e16883b305f905161d786f9028a1cc213fc5eb11a5090626686a104fd02461208609070601e42c3809121fd09063158833048212fa144c4351a6909061c181c3121e26dc0c7421b85a2080416c413d83ba07a412084e70a8e0904196860d04360a2422c813c85133e9c10dc1dd03d2090427386fb0512164c219821b08fe144418e82cb0fb20d12120c24109da07740f483b50df602cc02a831108aa33fa120c2f903ba07a41da86fb065a0a1429382230482003489c83cf053d09060ee81e900aa0c441ba41dd83ba139c06983e109d907761968241062a11fc37d8197027a20542f89069051e04bc0ee424186ca09042734365880e0eec1f0901709da479c2194241865a041c06983cb09da090417c43118bca179c219907d051d0ace188840d2376335433182b2844b15cc26a41d98856257a075c40b01d503a63a180e8804f089437f86b1004d04862928120811b076421a808d2286210422286d111c50aae2f3850b055622aa1a4c40308120cd218ac47f074605da058c0b107f50a0e21a837305050a4e7b887b708121d048aa829285cb0fe417242d785da1d0c1cb42b783463672159d10500510a563ab84d084af148c14e85531f41093e001824f0db21b5c75f415f82ba057c5574255833e317a0e0c33b038104862db83610136048408b41c189a2095c12a924703a20f2c0e04257884e0c541ce89c684ab491c1b28315059e205420785c922421afc299889906a908d676486d71d9503f607e917d04b222720e0c449062a172440a8235001214cc35f81c107a60cfc1a08407202e179c70e832b110e1ecc40992708383095417e839903820c2c6bc85171f250956204889905920a6c85786fb0a2e13144428f4b0f9602d40f287b3025e1c1c1a4828b1da50906111830b07b5085e1208ce88407080c9168b0e84071ab43558ae083030f7c100814981e205e2054c0a9005504f62738149086503f64088e7081e31d2c07880ed027a01040718203136e060413e801d08260f6414a851701fa03fc2be413d8406085c00e8543027a17942f3845e827b080c09e82d7042e060402089b704fa095c20d82b3056e095423d87ef05490ade201835d027a007416b8533067e0e9c48e42b390a6080a12bc217040606044db84ed027a0074273828f0bce0954429847e8253106c138812909bd080e10b82030d5a01044db818104fa41ec0c1825684070acc02089b7030209f4276833507a6106c2de893109ea0ecc10142b3830201044db827d0a661afc12bc00d0d75089e20882bb10120ada0c0cf6b0626010421b83b121c6095c20a80cd056606040aa8227115e41ea1d8c3b112320c4c8718489082a03340bf88b085670acc24443b1808241ec7b58791136e43d2140c38b07620c2210bc9b700821d6480e90f90d16085c28e860d086e13dc1408eaf0aba408436a90f50de609ec873455d8082085c28e875905020f7c26a841b203a1b141aa855d09bd13de02083df05f60c4c1aa840109ee11943ac82170a3a26dc2cb84d48abb16fc3f344f790a60032238c78d00b21d521f0c78b05f10d8604d852502310d364668696862f1a8427b4245848a0e4a189c7c1001a10441a68313062e11c4547800907c20d8416843e18402071427481790fde0fc21b0c0e307c20f7c0f4836107c911c63a580ed0f820034208847101e20a522abc2070402224a2a6d0712079035e29180d68a97173c2ab44f987ae13e21c6c3c1071913e63f9855c89b70f5488e83d6893b10c447e44538a46239a20cc1a1036a31921d5cee31dd6136c67743a18a2e21aa1cfc5e522450d363e0834c86c300ec1ec434d99be003219ec5d121450cce2e89040865f17ac8d78d0c85ef393416bc01d0011047e209811f04661d2c3f090e2858315dc187830b066909f613e8335060e13b2159c04f0029)))) (q (q (q (ReplayFast.packedGroup 6 0x2428f85eb0ace02746ff872b1bde0e1c83a818e813b1a1428f86ef0cca04d42648cdd013a43ba0ebcdf9028237dc2cc85910ace075c226800908ee17bc103868504a235ec1108def0e56408c6ff425183ae05046fb85990012133c2c8844d08ee08f66f88c6b006a11bc3ff877900b6021a110cfff070e14bc2ad4207828237dc2b381eb9c02431c2b48d7b21ee37ca0ebcdf918d605042b380011be61a1c0eb90c720b635ea0ebcdf9039f073c63541cd9bf200246fe8141095e12cc00284ff039a0ccc04e90ce839f00c46bd805b000237cc24c8df1006a1a1c0cb81411bee40042458dfe8063000424a8df2800302040a08df7040e37c41108001006215ac6bd878d11d21f52018c0010442017c0cb81d70f1a376c13186811bde12340e7880b1a821de4018808683af02040a081d703a6073e1038df1028237dc02881bf1af615ac11e8df90cce12a483c40018442081c6f88197028237dc0e78d7b0ad608f413f805f02821894128904d0001073e1038df104fe065c0a08df703d606fc6f78001039e1cac6ff41eb800a08846a080311c061d0c3ae8dfc839f08840a080811176081c6f881cf0ede40ac7bd805f03d646742b3823d04a218920f5c36d071e07aa11ec221040e37c402f8081032e08f46f7827104ff12a46fc42719c0612140a08df7097e199c1288807107e120439585371f8637fa128c48d0cf2435211ece030442081c6f8805f032e08f46ff8251204e0ce2128c1411bee14dc23e8481107a40ac24686811bf244146ed423d828237dc3388fc30a6e120441e902b091a19e46fc826d1bf9088602f8197028237dc70085690c5a201c40587290e4a20fc3bc8def1bfe120429b8215810e1c1c018835b1a8108360a08485010211a425e86851bee408c34b8dff0a7e42043fd883f0419081e0a08485010211a425e81971bee081c3fa87fb205620fc3168e010d0a1a5c8008dff0a7e0836240872b0ace15ac6f79101070e35ea103c141090a020423484bd1bee42046ff819703df19940a08df70d2e408c3218e010ad218b4403883f090214dc38141eb9bc6376a0a0cdf9028212d46354141828212c400241a99042134a0aac79120d905062508df3095637c401a851300be020408b814102aa021c3b8876f1f8240ac831851709fe40b45f88dfc82ab19e43408dfd00b2376a0a4c37f0cfd05066358117023206ac0cf8d410fc235ea086c7591c0502ce08384c3016611ec086854308be0cc41ff8cdf02aa04a6004820107e104361cc86fb0752105431780cd0bb62182059c4c3020e02cc1f88129021a0804004885f051e0c0c16440b38166479c4a78fa70012117c1cc859307fd04a620e841b07e226dc147410d821a0fc420a80cd040207ac00485db19be0dd41cc410d882a033421c80b323ce253c0f5851d0672176c67f4107867e181407b8009067e040e29285b711b503de07b83c10206222c400845681ef10e407b4103867e18145a988010aa23a0c5a640f781ee080454040eba406080a06dc33b001900ee1af83e307163e4427a403982d2433c15a87d0804f009c54280391546117401d8a950602036c3ab8ad915761ab41da812881b711743028027150a00e446f8ac50d5e081c3838e3e807711740138a8500722a8c01d86c5202a2aec18683b503522b6201dc027150a00e4551845d00761d5c56c820715761ab4857830d076a043201dc45d0c0a00e45518027150a101426888df15762b34562830d07422b6201cca7100722aec1df8027150a0c2c22e8ad90d5a00745628d791ebe0a5a01cc02714e2117480a893b0eae09fc34584d102061afc0318251152a2ac411e8e9a804f1f0422e400d81e200e401d8027001a05e410081f506bd00ee006802703ea00e415e831b01e2002401d840104020c4416c403b8072009c006831301e20d0c10081f509e900e618d831301e200ec27d833506aa0cfc1a18039020d00ee18d80f10076130c0bc8013057e041a01dc00d004e07d4189831b0a660af435f803b020e036a01dc0f1001a0c4c01d814107c900ee006841306260c6c29982bd0bca102439f88870f76417c11082c300122214415887f0f7e009c19180ab01c60f1c0758363025e1bdc7ab837106220bfa013c0270076052407883e4829300ec0a480f10a890526189831b0076052417d82bd0bca052407880630a36157a01dc31b06261afc2998027057a00ec00980db8a6e1d6437c8f5d23423d3201dc02706260c6c299803b057a107406d84c308ca0b3c1d28e510fda21942bf8ed481b707bc29b8519069100ee0f7802706360af429b8313066a0d541ae82f5074a0d22013c00d06260504189831b01e2107c083802709f60cfc01cc2f500760d02013c107057a0c4c18d853301e2107c2f284090e7e21fc3df80ab05360bec08382710bca102439f88870f76215c82f803903b61cdc211887f000e1efc0558215004e1b8436386c9054a083418f832101b5107e083835509860afc0bc417382e6154218dc01d00190af618984e9065603c422e841f020e10ec22f831b057910ee40a841f862613a4195841f0d5a0b34078845d001a0bec21d83bf083a104c2af85e7151e117a274c5430019139e356833509bf13d426ec20106850dc618c8371001904ce099801289b33a4c72944cd895e1582244ce491d1e096476240bf8626) (ReplayFast.packedGroup 6 0x3845dd8b35178a2a9418685e7083a157c1ce81210921038619d85ed0c5e38e405a80e1168e2d3c1558b5481c30bdc19d80e11802080456340e1881238e405e80b50a861d7c2f69067027e03dc31785bb001a14946bc8651110e045c3dd881301e635fc6a28b9a81171d2c06c811f067617b4317808b168e004c06dcbbb013f1e2c581408b8922053c20d8307214a40d43f387e90f7e3dc4045809f02da072204fc41b060e112c1498c3281172f342258b34801b0034085808b013e083418980db04022a1a06dc00d013e083408885430216022c10080e11549003606d8013001a042c06d808b023a300429181110c0a0c4c5a3809f0a86236c5dd858d0ec9047608580db0116302404583130216036c5a386af0a2e2c0c76a88631ee235e4009411181b60444009808b0626042c06d8111168e1024607809f06222c0a088c20d0222009c106808b02160c4c5438401013e2b741888a728223080404f410b801a17b40068603119216ac00640f78bda244206ac4770b620cba045c10b0116027c07b82010b32036c06a408b8222022c04f80f70402003406d80130c0a0474723812f02e63a0c5dc411d8116042c04f80f70402036c00986ad0e6e17fc0ed800d0b320c4c5da86bf1c3a21fc442882b0a4a3a0c449870717723cd4294897c8223036c0458177021703dc045809f01b60c4c08582011659042e04f80f70402036c1898b4b013e0eec006859901b60c4c10086fb0b26101c5a2873510e23dc48e0873b023a2d0207bc08b001a027c2cc820d0626042c1e08111151629ec37d8593004e1cd44388f71238240cc07b811d8d4e033c12b8e4682230c4c045810b001a083404f90a50c0a04445548a6706223a0c0134111801a0c4c1068111023a1a9c03180cf1c8e095c0978194823b0034085808b0626083404f83c1022217b40cb80db07ae058c1f48e0f23263832088c09f0b321d92085c0db041a022c54e831314fe027c2cc80d58eca004a045c20d001a150c08880270a52035471c810b016a08cc097801d06261afc08e81751596178c56985fd0a2e13146218c450115047610680db062629fc0a68012822303540068e39016a08cc0978543003a027c06d82010026044437c811d0bca45ba088c0db06262ffc5a284091c3a221c409847f180d035600e820d0626018c00e809f0402081a055c4950c560e4a04fc00d047a027c06d82090a46035472380cf0272072c08888410631027e04f80db1486036c04f89e9062627f4006878b05ee287a04fc0ab013e08fc20e823d0b1a003417b88491ca245a43f540ab813e08fc20e823d0b1a082418982fb13c20efc39988790fe210fc1fe8a8e813f09441898a0904a21c3c52a8401047e107417d800d05ee082451583b5087e1f9c3df80cf1c8e2a3c11e85230bd60c4c0558a1b0c0a027c806871105c627d40b18111096a0882128c25104aa1a9c11f841d04120c4c00682fb05ee391c06789f904ae0ed47ce8a0284ab08fc20e8313001a0bec7c482f713f1094600682f7047e1074839823d001a0bec4f2839f0b62289211fc209041a0c4c4e589df139200743c589ce847b0034229820884430ee411f40b18162176209cc1391c6d082600680090b6e082210ac005244a00fc6554209801a17b4104405187560e9c18a401580a20052106c0db136e0c62103c0db062604ca0f7c1ef0356066463241ef84aa34fa0f5c0fb07c1077606d81f2827b04f426a41d78a661afc13e8ed6839f05e40ad8464839b20540e1c0cd041506fe40a8008833b1b747a64177850a101485341658616088c00040b381660f6204ec12b22d9021e0b2829c80b70b4c0ad82d8806307740bb40018062027463581411bee06dc0004031813a31ac02d805d1af6376c0188def106637e2018c09d18d601746ed805f1be61a5402d8d7b028237dc39587291bfe400c7004001813a31ac0a08df71bf2070c70087290e4a37bc6ff8001006237c424c84771be618b44058779042900c66fc81411bee070c70087251bfe199404e8469069a05046fb81c31c021c946ff8df9013a31ac24f81ef1be500060048df9013a31ac0008df3093237c40df8d7b006a05046fb81c31c021c946ff87291bde00c40438775107e12040ce85370cf635020dfc09d18d600d40a08df7038638043948def006206fc6a085410902402c04341c3838637e44748df3013a31ac1068df0838737e4018809d18d605046fb84991be2070c6ff90810a7e1fec41f84808387408c6fc409d813a12bc6fc409d813a12946fc409d9be200c404e8005028237dc6f984b7038607346fe84ff090e200c7e081cf1bfe1c942368cd11c01073e6f98141013a12dc0e18031000a07346fe84ff090e201441186650dae40046fd86410d72133c26941cd9be6050404e84b7038637c401880051bee33546fd81cd1bfe1cac392846d1bde38043fa82ad2056376c034848c839b02740a0826d096d070e0a08df70cfa19e43408e011bfa376c1568def0e5609b46ff419d8a820674240409d896637e2018cdf9028237dc2cc803103ae12946f985691c02026c7018743039900c60a08df7013a081c0188d7b0ad637cc25281ce80631a140a08df7006231ac0e18def0e5640046ff409d828237dc2b381eb028237dc2cc8009099e164404e8d7b0ad637cc2528499047902760a08df70b32)) (q (ReplayFast.packedGroup 6 0x3fc3ac82c11dae48dc29940ff81e200340e08391027a09d400081fb012a03f4467807e81fb05742cc8d9880ff003417f841702ca0de2014c0290eb20704001809b017603c4006818b012e12bc25a813d236a09d4000809500fe037c2b0833902061224098407f8a9a23ba014c003013600a400684251f95017627a8207066900a63ac80f1001a06048c982c109ce3b5a003c759001a07b422a81030f35000e03f805d0006001c01482f8815b20542998739110e204c3d980b5127e11fc1a04029902a0e7416782c902aa1aac2f38029079a150c00482cd020a19d2014c2cf001a0bf48da86fb24ca332476981b704ea034c1844007800600343ac800703ae0096006864c800f01740148663082a033400380248053003420a80cd0576001e17581e4800701fc02e80fd001a0b3c21a802910960bcc17882f501e61ab4088875903820b4c00386850a7a000c38a82fe800f03c416c82d308420b3c204826f03b61cdc34b90010cd220541648d7910fe001c23180ad07e500a603f82cf00ba03f436280ff053604443ac802905ea047c40a82c8823f35e428b8842822303f40068ed709a2047c16040ff859e1aac042820f059103f633180b319aa212a059c193001a1dac141405d80ba02cc07e8f6b02a903f6705801d0d7d02ce02e8663001a009432686be804b40fc13d802480bb01fc00680b3059e021402e842b01fa113c20582fd236a44fa07ec00d01e20b6416781d905ea10ac227840b05fa0e8c09b82d303820be2042c2cf0d561ab4164845905e90176059807f0eb2030c02e851d03ea11aa02ec00d01e23c047578ca91c2a39f410d805d0109030e3ac82cf05fa07e48da84508167003405980c301a218f2061c0b3003a0692059c00d0166030c215844f08160692061c0b30a6600343ac81cb1d363b5c666843d0b1e004c1ec83350bce35e4443881310ca038c3bd8517006a3fac36f40b380fe003414281d90eb202cc16882cf0d5610f204cc0990002030c62e409991ca09ac44b407f801a026407e807f0a42083c08c895701a21b748c98c8504b2083203fc30502aa01fc6668c850eb2097c12c842b194a31d4175866920321734834407f82aa14cc03f8224805309dc006840d056600a415c8231207903f604c800d04d6099c130811102aa065436c86dd0a66070c07e80051bd60aec3ac903d01fe196c83841c38cd240f473d8e851d3a0bac25887591a9e0f6c06981be832b055474d8e791bd21d641758d4d0356002406983cd0349044604c826104ce0034290820f0232255c06886dd232637a204cc00d013203f43ac8815001a026407e87590002030c62e844902aa04442588c71032a325c0e18532832b003412e81b71cda00240698532822305540068099000204640ca825d022239b20cac155001a325c088c0cd0a65030e12d826918f502660068669041e40f434b87910d0a1a1c04c84b10232443c8dc80c3110607643ac40c3801a12c412782eb06ce00240e385af01a60f243ac82cb1b463ad42b7850c813319a434b820f0f2240f400681110012030c0d280e50a6602648138ed6822300340ca821705d604440d78c5681870a1433486970d0e1a141078791001a034c3ac80b31106129c17580c30d563b5a061c0c307e9085e0ca81b703560bac6aa420f801a148408c80d1221d083663a82611bd1081e07884dc8253081c6bc80f1025108260678394839303c40bc820106bd03b60768201001200742a440ed81e203b437d81c8840f03c426f41c581e20a940ad81c483a703c4006853b0711072e35f85331e010136732825d1919011e0068047009907262a183e6818f072430e80c68393068464f413185fa11041669085026235520dcc42b138d06a60db8da682fb06a48314175801a148c06786c300d50136026811882c305f4842411f819a10540bd818703760792063c1a11941027e0068119018e045c0e9889500ee027a082c6f90599040e19381050fc503b637c802681d7023415940b181620faa00ac01501e10256184838b044613d200ac01500cf003429180cf151e019c2de8e4702320fbc36180430f61005600a809501e10056078811f002901461338202802b26dc0ba80f10bda058c30380090082438c3a584370d7e0f5c0768471002a031c07d87e10532087407a816101d50056020845b0bda1afc00681631c6e085c00a81030a4a01420cac1951d4a06dc6454195836a06e4649417782ee06d40d68c5682ef322c0d58d5082eb20ec07841738976438425f416d878a418a0a7c2b71d85053669481a31a0504fe6da81a31e3d04e600681188107098402e819b010504760198267011104466498cbf0db23302042c033010a08a2085c3970db20d9a083cdbb033e32da081c1071681038655e815b17c1036e2db8c6d0971027e25c84bf0cce0d12045c33b0c0a022c04f801315ba036c10081030011036e04f833b0026022c56e8605001a148c0678e471a1a04640e5820114bd027e045833b0c0a17b4317800d013e148c0678e47003a343408c812f0396036c0708a8704022812070c6ad061a03841008247144d03861238aa481b7036c5a3409f867617b431780e1013e2d1a070c08b01c217b431786bf0c0a3a0c2f6862f0b76003439e87071da60c34107409f8116042c19d809e81170254045410b8bda18bc2dd833b001a) (ReplayFast.packedGroup 6 0x3d12008d1e70025001e00180130076065c00383d123ce07fa003c42b0076065c009895d000700ec0cb801f0006115407f8003003e004c01d81972092001a001c013019a000c01d819701e200340f990b7004e00440098029044e005c7ee806d021d00a600981d906ae0d3a00cc74701d1000e00980cd001a10ac07880130806007c208803b03e6076400c81ed03ca18bc33d90dd06ae17342ed86a72366000c0e781a302b60b6c2234003801a000c26a8515059e0c146c740038052015400183050df210ca001c003001a366a02ac003001a13646d04029800604146e74027803e004c01d8197102a11543ac80ff1052001a00cc03b032e14ac0ef4011802609e4208801f0076065c00884550ec603fa008c01103b2004a008c013082200640088021017e09e42158350803f0234009c027003e004c40a86bf001a01d40018ec9003e0d5418582ce803f01d402e803b032e000c07880790382205435f836500f2205402e8427001a007c05e802907da17c435e80f3048100a601480750006003403c88150d7e3b22014c07900ba015400f88150d7e003421389c700ea0c2c02b9069000600a4001835b020a3d2202bc07900aa0c2c40a86bf00ea00ec00181e31ade06bc0d58f3d1986128c08480fb1e423cb469585010535007e03c805d102a1afc0068427138e01d4001834f0f66015467b86bf00ea000c0068ec9003e0a2c727405580aa015a00fc07500060d5c11d801e80f3009c0068759066a000c71d82d080eb009c29988150a9e004a02ec05d00ea0c2c18082f880eb01d440a86bf0a66000c02d407580ba009c006801304fa07a43ac86ad1dae060c76d80e280bb13b41aa8027066a205419f85e700aa0f4c37d80ad00af0d541e9840700760cac18882f480ab0d540138335102a0cfc2f38533007600342a181f306560d7437c859f075e1962013c03b01e2137401d8197039203c40138055087200ec0cb851d1ca21fa47b886ad01da40ca013c4390076065c02e807501e201e40bc86ad004e015c21c803b032e00343ac851d01da3abc76b8da31dba0e0c33580b280eb10e4013904901e201e40bc8057007606640d184390076065c006875901da356c76390071db9009e21c80570076065c013875903a5009e03a840101e2146c21a8057087200ec0cb800d0c121d6428e8eaf0ea210fc1e8870f0fd21fac7b8876700f205e409487cf1332009a03cc201007501d6103803a80af10e4222403b80ea00247b5807506be13d4356805707c60c3407884fd083a002428e803b0abe26642f2844c80eb01e41b5907d00ae01d203cc057000601e429986bf0eb23d3203cc05719be479c03ac0030eb20ce43838f5080b700347644057902a002400690bd102a002406986bf0a6642e400180298e0e007e19c8f488007007c0018057066e03ac001868900ae43fc03c801b066e192c00f842b20da00a4006805b05ce0304004853303de25cc0e8405b80061a2402b833721fe01e400d8565221a192c8368029001a030408b80090a6612c409f814d079614240e2834105360c2c6ce405780061a2434b8713003e00a4078800d0382062c03a806f227604f402d8275000207ec04a907111de01fc02b80fc80b7007c00680030e2610340e640578962045a00fc02900061a24006801f00ae0a0402d86970eb23abc0c382c080b700a402b8281003e003422a87591d5d015e00f802900061a24006851d0d2e1d6475785590581007e00f805b065a000c885875900520604344800d0e261a5c836866700ae3db41604057801a3b740008ed71d6205ec35586ad028611d200fc0030d1220dc885875900520604006825300fa11543bb80571d6a3b746d18edf0e261a5c836867d0dd615bc00086551dae123410886a9003d016e1eb802980061a24014805b0382400483680850792217c3ac800d0582075476b83dd0a65021601481f50052000c02d81c10eb21c4c04d800d03f2030c7578e1504ce32a202dc029001a267c3ac80030e26026c01481970d12003403e913b0d2e41b422a8da30cce3b5c0868c9b1d6a3ac404282690e9a3abc1c28ede805300a4006842b1f4a000c38980d30c961a24078910d21fe464c800811700f2148429990b9067239646e982051a6500a601480030c964434160800d021e033c29986bf0d7500a60018689001a054419b40038052000c078800d00b60b5402286690822027406981f30856257c821903d20320d2c17585f50126174c0c788f107f50276001805b05aa19a404e80bb0eb210c48b540bb8052023422a80fe813b026c001405b8052003420a80cd1ed6082a014c0290006026c05d80f1001a024c02d818f1fbe3f7404e80ff0856182480c8665058e102c1b4409d81e200a4001809b00b6063c04e80931fba056425a84a5058210ac30490190b02199438784cd02220c2c1aa834309ea0d74081832a822303c416782d906120b4c16681038842051202dc003096a024c8c98029013602ec081805b102a0b0202dc0f10a6600240888e8d1c8a370c12c805a8223002429982c10346364c6c382590b3e0fb41664103800612d425784a50966464c014809b001a040c299814f0011040e07f842b01e2003447a88c12032160c332853b037e435c1938d9881ff00343ac851d07aa3aba014c003013602ec0068029232612cc25284af096a))) (q (q (ReplayFast.packedGroup 6 0x30a013c027092e04a2013c0d7007214840138637091e124c0dd8085056a03b42eb84cb0056130404d80b70ca246f409b8325025a45d41bf818e805718dc2478493010a06ec3488521010e03040159088820b12741ea402b856a03b426585d7021e0f5c1ea822f22ea0dfc82b802a810b06ec290808501fe23d427888c1009602742658239046e0304015834b117a04b406dc37f02160f52013c521010e035c01c8085026a19bc07f88f50562027406080cd05c2036c31580270296196c47040278cde03fc29082b1004d036e29080d70072021c09a866f01fe0ac406d8027a38a0d5c01340db8a4219bc04380db0daa08d2043c085010d035e29080850d0e12643348135010f13247b082b502b100e62908105001a00e4068808711e6126c0a44039828600e2043c00d020a148406880870d6a1a546f2814301ad041625180cd0c5600346f240db85520a9c07f40d78a4200e424d80d681871f54475856c813f027c09d800104d2325204fce0d1946099c75340478182026c059800d022e04fc02384bf09820df409280b30185011e06080b30316030402380b30136027a023c0b302a2042404d80b3001a045c039812102f6001c1e7816f0056011c06d400b810a002a071c08502c9030e06180e302090486006812081cf057c073412980f204a20c4c4b5025105fe7398ea104c232720bbc0790299058e069866c82c3003409e87e1022d054e059800d00f904c60598138824b02cc04680cf023e0492093c6610f1208b2092c7cd05c1044e0068112817b10bc05e81fc823b14d4157410b8852063a083c7910d2d02a607a812680c700340dc405b8166023405440518182034c02d8041096a1c1c02880b3001a3b3436e8f3080a3079c02783c3000e079c00683d71a12224a020c0c1009e016c06680b3001a04e408b811d008201240d3808d0116007c067801502c60144000820300c609740ae8d8f1b2e016436b8d9e80a302cc36e80510009010608e800d0166045c09c80c1009e016c0668041020e0f5c36e8176808304740598139001a045c05380c1009e016c066804102161b74092818f03824142085c11d001a02cc08b81390182013c02d810b026206ac6b4413180b202cc00691b912ae20540988202823b0304027805b023a0434059800d07ae118409386dd1915047600680b3022e04e4060805b00920234067800d02a61b7436b8c9b023a32620a9c0b3001a324436c8cbd023a32e2093c153193d04960cf81ab1a710476074817e806700cc11487a30239041e05983d708c203d402481a7033e369207ac1ab036a357202dc0d30182016c07a804f016600340b0813881eb016c06680c10166003407a8139022e059c02481a7020e33340cf8dd6820f03d406080d3101a016c05981390b3a049409381e1019e023407480bb020e0f4421880b0820f030406980f500b602cc09c80cf001a045c074880d0b3a049c04685d9115a059c0668049034e041c36d83f682ff22b401440f582ce043402d80c107ae03d20b0cc97033e06240b08d9c82cf0304027405b896a034c059800d00fa016c3838f4880b7016c0f3830f0176224a0b0c0492109056e04281048267007c0994153835a316a06fc15b1292059a021c0df037a010c05ec42f02fe054a010c021017a05820c5c0c3020904ce03182010265061e736825d192d060e3fc80a0830308341338259190905ee09f80a7022d031e00f86be8007031c001417582ea000a06ac0d50005022e045800281ef03dc00141799c72000a06dc0db000500e601c800282cb4944001407b80f6000a0b0c40f0005056e174800282b31f4400141518a06000a0a7c295000504860908002829b236c0014149865e000a0a2c54b0005050e1998002827f0d84001413d8466000a09bc21f0005035e06b80028263155400141299a1a000a08fd0ad000504463c08002821f24ec001410d86de000a084ce4d0005002e0058002820b422c00141039c6e000a07fd09d000503f6386800281e3405400140ed9f92000a075c603000503a630c800281c716cc00140d38b62000a066c5ab0005030e2f48002818316dc00140bf8c0e000a05dc757000502ce2928002815b189400140a98c46000a04ec61f0005025630d8002811b17b400140858bd6000a022c53109ca01143d48323017101fe23083d7077901f6768819d1e6501e6302800280eb0a24001407180061a3c2f587f7062e04d2036c0a120aa0472033c4ff0cf205f202ec1e71dd9013e02780030012391c291800d019e0464021811500ba069c04580d9003a019c40a87c10bd6422c25685b102c60f5c230923709e605d41de833d20220b5c2c589e7139216b44f2405d800601ec004404f8012013c01d4057991e31ec03486810491015600185eb0d0621d47b086d4809f033c004403f801a18c4179403b8006148c0068119096a12bc19740378246052402480a88063000c3f0812304320ba2014c5d9006e01c2013c9a30005007e3e08002802f079c77c4013807e1e4a008c7c70005003e0d49230800f0cec001c0070862000c009803b032e03c40068415019a00440e089c7069e00c4143800f23ce19ec1fc80170e4223bc43d839b009e058200bc003067200ec0cb80f1001a421c2dc83271d8a371c182858505fd004600380030076065c3ac904900221c1c19c85b9064e) (ReplayFast.packedGroup 6 0x365c6d88d9100ca00d40418089035604043b88d3d19aa3fb401c8040801700fc02a80451066002a033c08102610196059800d1b2e09846c8405781a619b402080b302c10156023804f036a02cc01f8da5010202cc006811702321f8407a404d8336378a01fc19f007b011c027403981660cb41ad8357000a08ac330865f1e6212ac78540138166004c657800d008e045c08c804f033e06ac6d987e11ac9004e05980131dca004404980bb004f011c07b83d68027004c0088167016603a406681ad034235940218db2802702cc78b80b31e2a00e40138013000a19a416a83591e361c948218f1c804f02cc78a84af1e0a00fc6b28541007a00e404b8093001a3acc02390050c961a243c381c120da001478c828d004d00fe01c80b31e2a024c175800500260ab4802864b1e3a07040b887251e35004e01c84af016600347598e7f04b2004a01cc0b31dca00e40598ee51e2a1cac78d4039a04602cc78a87291e39004e0598f051e2a00fc6b280130a6e14fc33d8f1a802702cc01c8005096e3c140068eb300260a1414691931e3100fe0598039000a12dc7828f15001a3acc097854100260a2c1468cf11e3203ec66a8663020e00fc0a282c51fae2baa01cc0b3096e3c1478a804705aa0bac1ac85611fde359201bc163097d00c607b8556804f049c19683d6802302cc05680b3002212d47994011806e009c25a8047016600e407d8167006202cc0068d2f1ae206b477d804d0022133c063807c809b19dc34088371d2900e60068037019a025c02380b3022a069c0814037895a12d4005803701f6059c0228153001a3c3c7688cf90db606640d08f4f1ae23bec02c80390a623ed472b40398cde06ea01bc00b004e033425a8167209600dc02280391a5e14040b58f52808b02cc7994039807234bc059800d0a02039c1c081f114de011403e4037896a0334013800b02ce412c2518039055a00da01cc0b3009a015428081f1007101560d08eee809b06846924039876229ba01bc5050115009e25184b51e45002e00580b31b7d0046032850102f9002e0068da30dba375c6e886db19aa3762000c0390016009c29084bf0972199c008804700f223b434b80010c820412008c0e3001700e401380110016148425d400b8a42002c01b8047000204f41eb4037808e00041ea83d700720044006847903760d4c06183770f0a0a8c00c402b817e02f200cc07914d5004629084ab102a0034023800107aa0f5c01b8039086200ac33184f1099601344ab801900aa019c0a081870dae0042026c43100f20e143aa805505ce092c27040378cd21a5c342804d006e043c000404d8a4200e415a8138806f19a4023852109560a7481e910f054203c426d4019808e00041ea80390a42009c00683d7099e006414e804f085a0c8c7c584bb221e255c16184b9022e03cc1b680670282013405087f51ef6015c12e819f0356363c01b8d4880cf1b740c04019808e00041ea842d0072148401384bb0cc600aa008c3ad02810006006801900d6148401c802700220004033824d049601c4389906d08ce021403440018a4200e401384cf016e1a3c1258071016e01644768cd50e2612ac2338001010b099c7e340018002314c1348ea31d423a7c0c1852c80e312ec26b809e80d31c4c8368467000209a48d38ea280cf10b46f2809905220bc4334868501b9004600c806b0a4200e40238027099e00440348de5013219a434b864100ce0c8c1224067916a11840bf805f00ce021c042406980d600e4013852100d2441433180710cce014425c40859d42021475140718646104c9054069802200e40138521097604e42778234802300e401380110a4223b405b907100f2033443d903d00e2006c08e84ba803301ac01c80270a42011c03484610136030400680b70d1e031483890f5207a006403e40c58a42011c01c802700d601a4230809b0182003405b8323085a0b9c20983fa8183003406080c5116a158c6488713131d031627f86db191d030664c826504be31dc6628713190d026e1e183bf147501a6035836d0072009c2908c9f00d2329c04d80b98db6322a034cc9d193e01a46458ca319aa1b7465240b79bca141c04c406986320b8c16f82c300d2315463e85010d0205b4124409b8632148464f8ca70dae328c6528663208601d2034c06900ca31f416e8c5480d70034023829f0072009c29080b701363aac6458ea100d63a8a05bc039004e148447680b719aa12ac91b40b78a4200e401384bb013e379423c816901a201c204dc087016e026c1de40b78db622d204dc7130db60f7a043cca704ce098477b8e110e2639ea042c0671d5501ae02f84cf00cd00e600a803880430034067802100d500e6059815b0072011c0698174807300340598039095a056a03dc03908f20dca01cc815004e011c0598039096e03344db807b010a0a7c1ea818f009e36a412180e0810b011c03d8039053e0f54684407b816603143288097085a0ca403d80b9246d01ee0e08047007201ec2c5801d07ad01ee0678047016600e403d807505da045203dc04f055a01ec3a183b080f70f0c1de4039816612bc01c837300f60bcc3258689085a03ba03dc0fb02b217540c440398cc623d40c4402b80f24062013c521004e125c0ad4027819e00e4013807b0292128c015407b80f618aa01cc687093241b407f402b801a)) (q (ReplayFast.packedGroup 5 0x25408b81190332316c02480bd0026014401484eb02e6198c00f8346802702cc0068c9103ba022c0ae8027003e03cc53140038b1a02cc1ce8cbd0006059a003c1670166327c06980cd0166318c0cc8c5b001a045c64890e30cf632ec00980f3003e022c003815d14c5004e0068047006202ec21581848017002c0098011096a011c05980bb015d004e00880470045002e0b38093000a0034005839d002607cc21281c110da257c028819300dd002e00281670016024c059802b004e36940cc8d5c8057002c25a804701660034015802d00a20f5c8de90c0805b024c07b402b8016024c07b80d3008e02cc1eb81b100b9002e00681f300a2007c40a86be800b0334002800b002203a40218011012a024c00f89111c8e1afc028402381760a7a009c0f708b5002e059800d02ce051c0544005819a000400980470166003400584b51066036c002802312ad001602380cd01b612d4059800d000a008e08c806d2371001602380cd01b602cc25a883318fe12ac655800d000a08540988167022e1f8462d80230f56378c1b683d501760102011c6611f823fb480f847280170334023800b0126025c06f8123021a009a005c0b3001a12ec02b81188003004c059800d0102015401e800b00020464011802b00ae12ea015c00d0166020408c80cd008e20cc015804b01ca46e445e8443111900ae0598081001a046408b87e100d61a041098073016a036402f8047244a255c044804d0ee21dbc1b68f7b20560644030848d20c6046c2fe84e3098e09cc052881f0a1e020c1c64023800200f402a803f0026017c04080b3001a365c0d58d3d004612ac1758005244a099c01980691b760edc8364023807e02cc6dc4001807a00fc0598001036e36da000c0b300aa020425f84b90016004c01e8001008e02ec1ea400181660244040836d06fe0e1c000802b244a00bc17581b300da46c2000c38706fe02cc0488667001a255c8d8805305d6008c0b48001025601b41a880c90225000685586f50002120a005c0b3001602b2015c0b3009a3a047f08e86801700f402a803f0026011401a800b010200340598119022e017c01c81f70fc201ac020836d005600b4025895700990106023800d030a0f5201ac045095600f402a803f0026017c02380b300ce002c02083d506da01c46d88d9100ca00d40264071808e0f541b683d7010202cc006837f00e201f4026806d12ad013602f804c80fb01b4912407181663a22036c8bd221d01ae0d58d4a80d302243b88fed016600346cb8db11b2200cc036904f010636ec2678285011e36f2020c0cd010200e4059800d022e13440238570807312ac04080b3001a) (q (ReplayFast.packedGroup 4 0xe000804707a9000600680b30046045c08c80a7002a001c82880470006013c0318431003e033c00081330d7e1062001c023001a02cc08b8119014e00540039051008e3364031800322ee0a7c0004003801a008c05981170232029c00a800720a203e402380250012116c27c800301a62032003c02f001e10b401380cd0026011c00680b30046045c0798015031a0ca4055800701ee00bc0158050802700bc0668027001e10b400680b30046045c07982e500520bc4003824d20da004a017c00d0166008c08b80f301ee009c0a78023008e1184001804e804f053c00680b30046045c0798026802703dc02840078046004c0034029885a3f447e982ef07f21f6a007c047029e00340598023022e03cc014800f07aa0002007c04701ee227a000c047009e008c00a800d00060334250818f00020fdc05c819f0db63652001c003001d00a60598029001a02cc011811700ea15e4016c013046900ae0aa80cf0075008e01180b3096a05da014c0eb019a0532011c011017602340498911008e02cc006807e802702cc0068119006e12ea005c42d0f41001e059800d04690016059800d012e032c08c40038166003408b81eb0231000600080b302ed00060b380010016000c0598cbc80070004002800b0166318c0018007193e0334023800d01d2) (ReplayFast.packedGroup 3 0x4059800d011a047c0018007000a03dc0bc85430826006c0498209022e03cc05180790a6a016c64087490161001e00180c6800b02cc028817680070004059808d023e007c00a8047001a001440a80cf1c8e007408c8115007603540d381570022016401080030e861dac8ee800b00f60f5414f8016800702cc0288110800302cc011800d022e04640538015000e03e403b802d01e2011c027801f0006000400680b30046045c08c80a7002a001c82883b30012023408f80790862006407e809d02661afc1bd86f103de01441a980b08013003405980230639)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31096 : (runProg 6 (evenMask 217) (s31096,get4 s31096 0) p31096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h52 h56 h60 h64 h72 h78 h80 h84 h100 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z783 16),(R Z4958 u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1502 29),Z5719,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),Z7510,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u93 Z1088 93),Z5213,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1754 100),Z6811,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2591 49),Z7605,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4256 u84 84),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u56 Z1205 56),(R (R Z5361 u84 84) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1984,Z7054,Z1984,Z1984⟩,⟨Z2965,(R Z7726 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z551,Z4532,Z551,Z551⟩,⟨Z1393,(R Z5530 u126 126),Z1393,Z1393⟩,⟨Z2236,Z7312,Z2236,Z2236⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z4982,Z883,Z883⟩,⟨(R u29 Z1565 29),Z5797,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2484 u80 80),Z7527,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z4071,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1127,(R Z5239 u103 103),Z1127,Z1127⟩,⟨(R u100 Z1852 100),Z6832,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2719 113),Z7634,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4326,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1267 29),Z5420,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u100 (R u72 Z2069 72) 100),Z7107,(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨(R u127 Z3044 127),(R Z7782 u52 52),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4623 u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1416,Z5566,Z1416,Z1416⟩,⟨(R u60 Z2261 60),Z7340,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,Z5007,Z943,Z943⟩,⟨Z1637,Z6223,Z1637,Z1637⟩,⟨(R u113 Z2511 113),(R Z7545 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4103,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1147,(R Z5266 u126 126),Z1147,Z1147⟩,⟨(R u100 Z1870 100),Z6865,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2785 u126 126),(R Z7667 u52 52),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4390 u103 103),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1329,Z5455,Z1329,Z1329⟩,⟨Z2151,Z7203,Z2151,Z2151⟩,⟨Z3183,Z7825,Z3183,Z3183⟩⟩,⟨⟨Z595,(R Z4687 u126 126),Z595,Z595⟩,⟨(R u60 Z1432 60),(R Z5617 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2301 45),(R Z7377 u52 52),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z995,(R Z5049 u126 126),Z995,Z995⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6768,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z7564,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z4218,Z317,Z317⟩,⟨Z1183,(R Z5318 u84 84),Z1183,Z1183⟩,⟨Z1945,(R Z6953 u52 52),Z1945,Z1945⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),Z7689,(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z525,(R Z4463 u126 126),Z525,Z525⟩,⟨Z1354,Z5494,Z1354,Z1354⟩,⟨Z2186,Z7243,Z2186,Z2186⟩,Z3325⟩,⟨⟨(R u78 Z714 78),(R Z4937 u84 84),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1472 29),Z5657,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),Z7492,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4964 u126 126),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u29 Z1509 29),(R Z5726 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7514,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3878,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1101,Z5217,Z1101,Z1101⟩,⟨(R Z1787 u36 36),(R Z6817 u64 64),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2605 113),(R Z7611 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4266 u84 84),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1212,(R Z5383 u84 84),Z1212,Z1212⟩,⟨Z1996,Z7084,Z1996,Z1996⟩,⟨(R Z2996 u124 124),(R Z7740 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z558,(R Z4546 u126 126),Z558,Z558⟩,⟨Z1401,Z5536,Z1401,Z1401⟩,⟨Z2240,Z7316,Z2240,Z2240⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z4986,Z906,Z906⟩,⟨(R u93 Z1582 93),(R Z5809 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z7532,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4079,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,(R Z5245 u126 126),Z1134,Z1134⟩,⟨(R u100 Z1856 100),(R Z6838 u64 64),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2736 56),Z7638,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5426,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z7153,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3062 60),Z7798,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z575,(R Z4630 u103 103),Z575,Z575⟩,⟨(R u60 Z1420 60),(R Z5575 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2272,(R Z7347 u52 52),Z2272,Z2272⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,Z5023,Z962,Z962⟩,⟨Z1645,Z6681,Z1645,Z1645⟩,⟨(R u113 Z2515 113),Z7549,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4116 u126 126),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1158,Z5280,Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z6875,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2794 56),(R Z7673 u52 52),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z499,Z4404,Z499,Z499⟩,⟨Z1333,Z5459,Z1333,Z1333⟩,⟨Z2159,Z7215,Z2159,Z2159⟩,⟨(R u127 Z3246 127),(R Z7834 u52 52),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z605,(R Z4921 u84 84),Z605,Z605⟩,⟨Z1442,(R Z5623 u126 126),Z1442,Z1442⟩,⟨(R u45 Z2308 45),Z7381,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1003,(R Z5196 u84 84),Z1003,Z1003⟩,⟨Z1712,Z6793,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z7571,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4223 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1190,(R (R Z5325 u84 84) u126 126),Z1190,Z1190⟩,⟨Z1957,Z6971,Z1957,Z1957⟩,⟨Z2893,(R Z7706 u52 52),Z2893,Z2893⟩⟩,⟨⟨Z536,Z4487,Z536,Z536⟩,⟨Z1358,Z5510,Z1358,Z1358⟩,⟨Z2197,(R Z7266 u52 52),Z2197,Z2197⟩,Z3335⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4941 u84 84),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1477 29),Z5673,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z7496,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4970,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5733,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2442 16),Z7518,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u72 Z172 72),Z4055,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1114,Z5226,Z1114,Z1114⟩,⟨(R u100 Z1800 100),Z6821,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2615 113),(R Z7618 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4282 u84 84) u103 103),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1229,(R (R Z5392 u84 84) u103 103),Z1229,Z1229⟩,⟨Z2003,Z7088,Z2003,Z2003⟩,⟨(R u60 Z3002 60),Z7760,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z562,Z4595,Z562,Z562⟩,⟨Z1407,Z5552,Z1407,Z1407⟩,⟨(R u60 Z2245 60),Z7324,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R Z4994 u103 103),Z927,Z927⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5823 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2497 49),Z7536,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4088,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,Z5251,Z1138,Z1138⟩,⟨(R u100 Z1861 100),Z6851,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2752,(R Z7651 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z475,Z4350,Z475,Z475⟩,⟨Z1311,(R Z5435 u103 103),Z1311,Z1311⟩,⟨(R u109 Z2116 109),Z7163,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7805 u52 52),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z579,Z4651,Z579,Z579⟩,⟨Z1424,Z5593,Z1424,Z1424⟩,⟨(R u100 Z2279 100),Z7354,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z984 u84 84),(R Z5030 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1655 u80 80),Z6723,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),(R Z7553 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4195,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1171,(R Z5287 u103 103),Z1171,Z1171⟩,⟨Z1925,Z6887,Z1925,Z1925⟩,⟨(R u127 Z2828 127),(R (R Z7677 u52 52) u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4428,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1344,Z5476,Z1344,Z1344⟩,⟨Z2175,Z7227,Z2175,Z2175⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7841 u52 52) u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4925,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5630 u103 103) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z7387 u52 52) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R Z5201 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1735 u36 36),Z6799,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2556 113),(R Z7577 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4231,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1196,(R Z5341 u84 84),Z1196,Z1196⟩,⟨Z1971,Z7001,Z1971,Z1971⟩,⟨(R u113 Z2933 113),Z7713,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,Z4519,Z542,Z542⟩,⟨Z1369,Z5515,Z1369,Z1369⟩,⟨Z2210,(R (R Z7282 u52 52) u64 64),Z2210,Z2210⟩,Z3352⟩,⟨⟨(R u16 Z729 16),(R Z4946 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1485 93),(R Z5681 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7502,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4974,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5745 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2467,Z7523,Z2467,Z2467⟩⟩,⟨⟨(R u100 Z182 100),Z4063,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1121,(R Z5233 u126 126),Z1121,Z1121⟩,⟨(R u100 Z1847 100),Z6825,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2681,Z7625,Z2681,Z2681⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z4306 u84 84) u126 126),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5403 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u56 Z2038 56),Z7092,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3037 127),Z7771,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u16 Z566 16),Z4604,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1411,(R Z5559 u103 103),Z1411,Z1411⟩,⟨(R u60 Z2252 60),Z7336,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z5003,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1606,(R Z5841 u126 126),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z7541,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4096,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1143,(R Z5260 u103 103),Z1143,Z1143⟩,⟨(R u100 Z1866 100),Z6859,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7662,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4363 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1322,(R Z5441 u126 126),Z1322,Z1322⟩,⟨Z2138,Z7176,Z2138,Z2138⟩,⟨(R Z3179 u64 64),(R Z7811 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4667 u126 126),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1428 60),Z5601,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2291 u124 124),(R Z7371 u52 52),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,Z5037,Z990,Z990⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6753,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z7558,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z4203,Z300,Z300⟩,⟨Z1178,(R Z5296 u126 126),Z1178,Z1178⟩,⟨Z1936,Z6949,Z1936,Z1936⟩,⟨(R u56 Z2844 56),Z7683,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z512,Z4447,Z512,Z512⟩,⟨Z1348,(R (R Z5486 u103 103) u126 126),Z1348,Z1348⟩,⟨Z2182,Z7234,Z2182,Z2182⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7845 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4930,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),Z5638,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7394 u64 64),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5208,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1750 100),(R Z6805 u64 64),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2587 49),Z7583,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4246 u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1200,(R Z5352 u84 84),Z1200,Z1200⟩,⟨Z1975,(R (R Z7026 u52 52) u64 64),Z1975,Z1975⟩,⟨(R u60 Z2958 60),(R Z7720 u52 52),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z546,(R Z4524 u103 103),Z546,Z546⟩,⟨Z1389,Z5523,Z1389,Z1389⟩,⟨Z2224,Z7307,Z2224,Z2224⟩,Z3359⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4953,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5693,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),(R Z7506 u52 52),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z784 16),Z4959,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1504 29),Z5720,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z7511 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z155,Z3875,Z155,Z155⟩,⟨Z1091,(R Z5214 u103 103),Z1091,Z1091⟩,⟨Z1763,(R Z6812 u52 52),Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R Z7606 u52 52),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4258 u84 84),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1206,(R Z5367 u84 84),Z1206,Z1206⟩,⟨Z1987,Z7063,Z1987,Z1987⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7731 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z555,Z4533,Z555,Z555⟩,⟨Z1394,Z5533,Z1394,Z1394⟩,⟨Z2237,Z7313,Z2237,Z2237⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R Z4983 u103 103),Z894,Z894⟩,⟨(R u29 Z1567 29),(R Z5800 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z7528,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z207 1),Z4075,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1128,Z5240,Z1128,Z1128⟩,⟨(R u100 Z1853 100),(R Z6833 u52 52),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2720 113),Z7635,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z5422,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2071 72),Z7110,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z3049 u124 124),(R (R Z7786 u52 52) u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4625 u103 103),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1417 60),Z5567,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2264 u36 36),(R Z7342 u64 64),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z957,(R Z5010 u126 126),Z957,Z957⟩,⟨Z1639,Z6609,Z1639,Z1639⟩,⟨(R u113 Z2512 113),(R Z7546 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4104,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1148,(R Z5277 u103 103),Z1148,Z1148⟩,⟨Z1871,(R Z6869 u52 52),Z1871,Z1871⟩,⟨(R (R Z2786 u120 120) u126 126),Z7668,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4395,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1330,(R Z5456 u103 103),Z1330,Z1330⟩,⟨Z2156,Z7206,Z2156,Z2156⟩,⟨(R u127 Z3242 127),(R Z7826 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z599,(R Z4702 u126 126),Z599,Z599⟩,⟨(R u60 Z1433 60),Z5618,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2302 45),Z7378,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,(R Z5193 u84 84),Z997,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6771,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z7567,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z320,Z4219,Z320,Z320⟩,⟨Z1184,(R Z5320 u84 84),Z1184,Z1184⟩,⟨Z1946,Z6954,Z1946,Z1946⟩,⟨(R (R u56 Z2864 56) u64 64),Z7692,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z531,(R Z4464 u126 126),Z531,Z531⟩,⟨Z1355,(R Z5497 u126 126),Z1355,Z1355⟩,⟨Z2187,Z7254,Z2187,Z2187⟩,Z3327⟩,⟨⟨(R u78 Z715 78),(R Z4938 u84 84),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1473 29),Z5658,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z7493,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4966,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u93 Z1527 93),(R Z5727 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),Z7515,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z165 u36 36),Z3879,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1107,(R Z5220 u126 126),Z1107,Z1107⟩,⟨(R Z1788 u36 36),Z6818,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2612 113),(R Z7612 u52 52),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z395 72),(R Z4270 u84 84),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u56 Z1214 56),(R Z5384 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1999,Z7085,Z1999,Z1999⟩,⟨(R Z2997 u126 126),Z7745,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z559,(R Z4547 u126 126),Z559,Z559⟩,⟨Z1402,Z5537,Z1402,Z1402⟩,⟨Z2241,Z7318,Z2241,Z2241⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R Z4989 u126 126),Z907,Z907⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5817 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2492 49),(R Z7533 u52 52),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4080,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1135,Z5247,Z1135,Z1135⟩,⟨(R u100 Z1858 100),Z6840,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 Z2748 56),Z7639,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4343,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,(R Z5429 u126 126),Z1304,Z1304⟩,⟨(R u45 Z2089 45),(R Z7158 u52 52),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3068 60),Z7800,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4631 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1421,(R Z5579 u126 126),Z1421,Z1421⟩,⟨(R u100 Z2273 100),Z7348,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,Z5024,Z979,Z979⟩,⟨Z1647,Z6683,Z1647,Z1647⟩,⟨(R u113 Z2516 113),Z7550,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4190 u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1167,(R Z5283 u126 126),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6876,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2797 56),(R Z7674 u52 52),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z500,(R Z4415 u126 126),Z500,Z500⟩,⟨Z1335,(R Z5462 u126 126),Z1335,Z1335⟩,⟨Z2160,Z7219,Z2160,Z2160⟩,⟨(R u127 Z3254 127),(R Z7835 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z606,Z4922,Z606,Z606⟩,⟨Z1445,(R Z5625 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2312 45),(R Z7382 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,(R Z5197 u84 84),Z1006,Z1006⟩,⟨Z1729,Z6794,Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R Z7572 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4224 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1192,(R Z5333 u84 84),Z1192,Z1192⟩,⟨Z1960,Z6982,Z1960,Z1960⟩,⟨(R u49 Z2895 49),Z7707,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z537,Z4495,Z537,Z537⟩,⟨Z1359,Z5512,Z1359,Z1359⟩,⟨Z2198,Z7268,Z2198,Z2198⟩,Z3339⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4943 u84 84),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1479 29),Z5674,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2357 109),Z7497,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4971 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5736 u126 126),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u16 Z2450 16),Z7519,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z4056,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1117,(R Z5227 u103 103),Z1117,Z1117⟩,⟨(R u100 Z1801 100),Z6822,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2616 113),(R Z7620 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z402 72),(R Z4286 u84 84),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u72 Z1230 72),(R Z5397 u84 84),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2030,(R Z7089 u52 52),Z2030,Z2030⟩,⟨(R u60 Z3007 60),Z7761,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z563,Z4599,Z563,Z563⟩,⟨Z1408,Z5553,Z1408,Z1408⟩,⟨Z2246,Z7327,Z2246,Z2246⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),Z4995,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z5826 u103 103) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),Z7537,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4090 u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1139,Z5253,Z1139,Z1139⟩,⟨(R u100 Z1863 100),Z6856,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2754,Z7652,Z2754,Z2754⟩⟩,⟨⟨(R Z480 u14 14),Z4351,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1315,Z5436,Z1315,Z1315⟩,⟨(R u109 Z2122 109),Z7164,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R Z7807 u52 52) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z580,Z4654,Z580,Z580⟩,⟨Z1425,(R Z5596 u126 126),Z1425,Z1425⟩,⟨Z2281,Z7362,Z2281,Z2281⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u84 84),(R Z5031 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1656 u80 80),Z6736,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2521 113),(R Z7554 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4196,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1172,(R (R Z5290 u103 103) u126 126),Z1172,Z1172⟩,⟨Z1930,Z6909,Z1930,Z1930⟩,⟨(R u127 Z2831 127),Z7679,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u78 Z504 78),Z4435,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1345,(R Z5479 u126 126),Z1345,Z1345⟩,⟨Z2177,Z7230,Z2177,Z2177⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7842 u52 52) u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4926,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5632,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z7389,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1056 29),(R Z5202 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1736 u36 36),(R Z6800 u52 52),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2557 113),Z7579,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4234,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1197,(R Z5345 u84 84),Z1197,Z1197⟩,⟨Z1972,Z7009,Z1972,Z1972⟩,⟨(R u113 Z2934 113),Z7715,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z543,Z4520,Z543,Z543⟩,⟨Z1380,Z5516,Z1380,Z1380⟩,⟨Z2211,Z7284,Z2211,Z2211⟩,Z3353⟩,⟨⟨Z741,(R Z4947 u84 84),Z741,Z741⟩,⟨(R u93 Z1486 93),(R Z5682 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7503,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4977 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5790 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,Z7524,Z2473,Z2473⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z4064,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1122,Z5235,Z1122,Z1122⟩,⟨(R u100 Z1848 100),(R Z6828 u64 64),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2682 49),(R Z7626 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,(R (R Z4308 u84 84) u126 126),Z406,Z406⟩,⟨Z1254,(R (R Z5406 u84 84) u126 126),Z1254,Z1254⟩,⟨(R u56 Z2044 56),Z7093,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3038 127),Z7773,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z567,(R Z4614 u126 126),Z567,Z567⟩,⟨Z1412,(R Z5560 u103 103),Z1412,Z1412⟩,⟨(R u60 Z2254 60),(R Z7337 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R Z5004 u103 103),Z934,Z934⟩,⟨(R u16 Z1612 16),(R Z5845 u126 126),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2508 113),Z7542,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4099,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1144,Z5261,Z1144,Z1144⟩,⟨(R u100 Z1867 100),Z6860,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7663,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z488,(R Z4364 u126 126),Z488,Z488⟩,⟨Z1323,Z5445,Z1323,Z1323⟩,⟨Z2144,Z7177,Z2144,Z2144⟩,⟨(R Z3180 u64 64),Z7813,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z585,(R Z4668 u126 126),Z585,Z585⟩,⟨(R u60 Z1429 60),Z5602,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2297 45),Z7372,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z991,(R Z5040 u126 126),Z991,Z991⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6756,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z7559,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z314,Z4210,Z314,Z314⟩,⟨Z1179,Z5298,Z1179,Z1179⟩,⟨Z1937,Z6950,Z1937,Z1937⟩,⟨(R u56 Z2850 56),(R Z7684 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z518,Z4450,Z518,Z518⟩,⟨Z1349,Z5488,Z1349,Z1349⟩,⟨Z2183,(R Z7237 u64 64),Z2183,Z2183⟩,⟨Z3317,Z7846,Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4931,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5645 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z7489,Z2329,Z2329⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z5209,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1751 100),Z6806,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2588 49),Z7584,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4247 u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1201,(R Z5354 u84 84),Z1201,Z1201⟩,⟨Z1976,Z7028,Z1976,Z1976⟩,⟨(R u60 Z2959 60),(R (R Z7722 u52 52) u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z547,Z4527,Z547,Z547⟩,⟨Z1390,(R Z5524 u103 103),Z1390,Z1390⟩,⟨Z2225,Z7308,Z2225,Z2225⟩,Z3370⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4954,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5700 u126 126),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2386 45),Z7507,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z787 16),Z4960,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1505 29),(R Z5723 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7512,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z162 u8 8),Z3876,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1095,Z5215,Z1095,Z1095⟩,⟨Z1765,Z6813,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z7608,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4260 u84 84),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u56 Z1208 56),(R Z5368 u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1989,Z7082,Z1989,Z1989⟩,⟨(R (R Z2994 u124 124) u126 126),Z7733,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4535,Z556,Z556⟩,⟨Z1395,(R Z5534 u103 103),Z1395,Z1395⟩,⟨Z2238,(R Z7314 u52 52),Z2238,Z2238⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z896,Z4984,Z896,Z896⟩,⟨(R u93 Z1580 93),Z5802,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2486 u80 80),Z7529,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z218,Z4077,Z218,Z218⟩,⟨Z1132,Z5241,Z1132,Z1132⟩,⟨(R u100 Z1854 100),Z6834,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2726 113),Z7636,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z5424,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 (R u72 Z2074 72) 100),(R Z7127 u64 64),(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨(R u60 Z3055 60),Z7788,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,(R Z4627 u103 103),Z573,Z573⟩,⟨Z1418,(R Z5570 u126 126),Z1418,Z1418⟩,⟨Z2269,Z7345,Z2269,Z2269⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z959,(R Z5021 u103 103),Z959,Z959⟩,⟨Z1641,Z6611,Z1641,Z1641⟩,⟨(R u113 Z2513 113),Z7547,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4114 u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1154,Z5278,Z1154,Z1154⟩,⟨(R u45 Z1873 45),(R Z6870 u52 52),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,Z7670,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z497 78),Z4402,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1331,Z5457,Z1331,Z1331⟩,⟨Z2157,Z7207,Z2157,Z2157⟩,⟨(R u127 Z3243 127),(R Z7831 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z600,(R Z4703 u126 126),Z600,Z600⟩,⟨Z1434,Z5619,Z1434,Z1434⟩,⟨(R u45 Z2303 45),Z7379,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1000,(R Z5194 u84 84),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6774,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z7568,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4220,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1186,(R Z5321 u84 84),Z1186,Z1186⟩,⟨Z1948,Z6955,Z1948,Z1948⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),Z7697,(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨Z533,Z4470,Z533,Z533⟩,⟨Z1356,(R Z5501 u126 126),Z1356,Z1356⟩,⟨Z2188,Z7257,Z2188,Z2188⟩,Z3331⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4939 u84 84),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1474 29),(R Z5661 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z7494,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4967,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5730 u103 103) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7516 u52 52),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3881,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1108,Z5222,Z1108,Z1108⟩,⟨(R Z1789 u36 36),Z6819,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2613 113),Z7613,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4278 u84 84),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u56 Z1216 56),(R Z5385 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2000,Z7086,Z2000,Z2000⟩,⟨(R (R Z2998 u124 124) u126 126),Z7751,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z560,(R Z4548 u126 126),Z560,Z560⟩,⟨Z1404,(R Z5540 u126 126),Z1404,Z1404⟩,⟨Z2242,(R Z7319 u64 64),Z2242,Z2242⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨Z908,Z4991,Z908,Z908⟩,⟨(R u93 Z1590 93),(R Z5818 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z7534,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4086,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1136,Z5249,Z1136,Z1136⟩,⟨(R u100 Z1859 100),Z6841,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u56 Z2749 56),Z7640,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z455 u77 77),Z4347,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R Z7159 u52 52),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7803 u52 52),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4632 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1422 60),Z5587,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2275,Z7349,Z2275,Z2275⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R Z5027 u126 126),Z980,Z980⟩,⟨Z1650,(R Z6685 u64 64),Z1650,Z1650⟩,⟨(R u113 Z2517 113),(R Z7551 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4192 u84 84),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1169,(R Z5285 u103 103),Z1169,Z1169⟩,⟨(R Z1920 u103 103),(R Z6877 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2803,(R Z7675 u52 52),Z2803,Z2803⟩⟩,⟨⟨Z501,Z4426,Z501,Z501⟩,⟨Z1336,Z5474,Z1336,Z1336⟩,⟨Z2162,Z7222,Z2162,Z2162⟩,⟨(R u127 Z3255 127),(R (R Z7836 u52 52) u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z607,Z4923,Z607,Z607⟩,⟨Z1451,(R Z5626 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R Z7383 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3856,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1013 u52 52),(R Z5199 u84 84),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1733 u36 36),Z6795,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2554 113),Z7573,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4227,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1193,(R Z5335 u84 84),Z1193,Z1193⟩,⟨Z1968,Z6984,Z1968,Z1968⟩,⟨(R u49 Z2901 49),Z7709,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z539,Z4496,Z539,Z539⟩,⟨Z1360,(R Z5513 u103 103),Z1360,Z1360⟩,⟨Z2199,Z7269,Z2199,Z2199⟩,Z3341⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4944 u84 84) u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1483 29),Z5675,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7500 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4972,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5738,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u16 Z2453 16),(R Z7521 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4058 u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1118,Z5228,Z1118,Z1118⟩,⟨(R Z1817 u103 103),(R Z6823 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7622 u52 52) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z4294 u84 84),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u72 Z1235 72),(R Z5398 u84 84),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2032,Z7090,Z2032,Z2032⟩,⟨(R u60 Z3009 60),Z7769,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z564,Z4602,Z564,Z564⟩,⟨Z1409,Z5554,Z1409,Z1409⟩,⟨(R u60 Z2248 60),Z7332,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),Z4997,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5830 u103 103) u126 126),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),Z7539,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,(R Z4091 u103 103),Z247,Z247⟩,⟨Z1140,(R Z5256 u126 126),Z1140,Z1140⟩,⟨(R u100 Z1864 100),(R Z6857 u52 52),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2770,(R Z7659 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z481 u14 14),Z4352,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1316,Z5437,Z1316,Z1316⟩,⟨Z2133,Z7165,Z2133,Z2133⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7809,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4655,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 Z1426 60),Z5599,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u100 Z2283 100),Z7365,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3527⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨(R Z986 u84 84),(R (R Z5034 u103 103) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1657 u80 80),Z6737,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2522,(R Z7555 u52 52),Z2522,Z2522⟩⟩,⟨⟨(R u78 Z291 78),Z4198,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1173,Z5292,Z1173,Z1173⟩,⟨Z1931,Z6946,Z1931,Z1931⟩,⟨(R (R Z2836 u103 103) u120 120),Z7680,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z505,Z4443,Z505,Z505⟩,⟨Z1346,(R Z5482 u103 103),Z1346,Z1346⟩,⟨Z2178,Z7231,Z2178,Z2178⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7843,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4928,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5633,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z7390,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1057 29),(R Z5203 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1737,Z6801,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z7580,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4235,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1198,(R Z5347 u84 84),Z1198,Z1198⟩,⟨Z1973,Z7017,Z1973,Z1973⟩,⟨(R Z2942 u125 125),(R Z7718 u52 52),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z544,(R Z4522 u103 103),Z544,Z544⟩,⟨Z1383,(R Z5519 u126 126),Z1383,Z1383⟩,⟨Z2212,Z7285,Z2212,Z2212⟩,Z3355⟩,⟨⟨Z750,(R (R Z4950 u84 84) u126 126),Z750,Z750⟩,⟨(R u93 Z1489 93),(R (R Z5685 u103 103) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z7504,Z2382,Z2382⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4979,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5794 u103 103) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2478,(R Z7525 u52 52),Z2478,Z2478⟩⟩,⟨⟨Z194,Z4066,Z194,Z194⟩,⟨Z1124,Z5236,Z1124,Z1124⟩,⟨(R u100 Z1849 100),Z6830,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2708 113),(R Z7629 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4319,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R (R Z5410 u84 84) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z7094 u64 64),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u127 Z3042 127),Z7774,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z569,(R Z4615 u126 126),Z569,Z569⟩,⟨Z1413,(R Z5561 u103 103),Z1413,Z1413⟩,⟨Z2255,Z7338,Z2255,Z2255⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z5005,Z941,Z941⟩,⟨(R u16 Z1623 16),(R Z5855 u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2509 113),Z7543,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4100,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1145,Z5262,Z1145,Z1145⟩,⟨(R u100 Z1868 100),(R Z6862 u64 64),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2783 u120 120),Z7664,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z489,Z4378,Z489,Z489⟩,⟨Z1327,Z5447,Z1327,Z1327⟩,⟨Z2145,Z7180,Z2145,Z2145⟩,⟨(R Z3181 u64 64),(R Z7818 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z593,Z4675,Z593,Z593⟩,⟨Z1430,Z5603,Z1430,Z1430⟩,⟨(R u45 Z2298 45),Z7373,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z5042,Z992,Z992⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6757,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7560 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z315,Z4211,Z315,Z315⟩,⟨Z1180,(R Z5301 u126 126),Z1180,Z1180⟩,⟨Z1940,Z6951,Z1940,Z1940⟩,⟨(R u56 Z2856 56),(R Z7686 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z519,Z4451,Z519,Z519⟩,⟨Z1350,Z5489,Z1350,Z1350⟩,⟨Z2184,Z7240,Z2184,Z2184⟩,⟨Z3319,(R Z7847 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4932,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),Z5654,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z7490,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z5210,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1752 100),Z6807,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2589 49),(R Z7587 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4248 u126 126),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1202,(R Z5356 u84 84),Z1202,Z1202⟩,⟨Z1978,Z7029,Z1978,Z1978⟩,⟨(R u60 Z2962 60),Z7724,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z548,Z4528,Z548,Z548⟩,⟨Z1391,Z5525,Z1391,Z1391⟩,⟨Z2231,Z7309,Z2231,Z2231⟩,Z3372⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4955,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1500,(R Z5717 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2393 45),Z7508,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 Z796 16),Z4961,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1507 29),(R Z5725 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z7513,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3877,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1096,Z5216,Z1096,Z1096⟩,⟨(R Z1786 u36 36),Z6814,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2604 113),Z7610,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z391 72),(R Z4262 u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u56 Z1210 56),(R (R Z5371 u84 84) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1994,Z7083,Z1994,Z1994⟩,⟨(R (R Z2995 u124 124) u126 126),Z7738,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z557,Z4536,Z557,Z557⟩,⟨Z1396,Z5535,Z1396,Z1396⟩,⟨Z2239,Z7315,Z2239,Z2239⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z4985,Z904,Z904⟩,⟨(R u93 Z1581 93),(R Z5805 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2487 u80 80),Z7531,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z4078,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z5242,Z1133,Z1133⟩,⟨(R u100 Z1855 100),Z6835,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2734,(R Z7637 u52 52),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z4334,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z5425,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z7148,Z2083,Z2083⟩,⟨(R u60 Z3056 60),Z7789,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,(R Z4628 u103 103),Z574,Z574⟩,⟨Z1419,Z5572,Z1419,Z1419⟩,⟨(R u100 Z2270 100),Z7346,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,Z5022,Z960,Z960⟩,⟨Z1643,Z6679,Z1643,Z1643⟩,⟨(R u113 Z2514 113),Z7548,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4115 u126 126),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1155,Z5279,Z1155,Z1155⟩,⟨(R u45 Z1886 45),(R (R Z6873 u52 52) u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2791 56),(R Z7672 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4403,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1332,Z5458,Z1332,Z1332⟩,⟨Z2158,(R Z7209 u52 52),Z2158,Z2158⟩,⟨(R u127 Z3245 127),(R Z7833 u52 52),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z601,(R Z4704 u126 126),Z601,Z601⟩,⟨Z1440,Z5620,Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z7380,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1001,(R Z5195 u84 84),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6775,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z7570,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4222 u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1187,(R Z5322 u84 84),Z1187,Z1187⟩,⟨Z1949,Z6957,Z1949,Z1949⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),Z7700,(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z534,Z4479,Z534,Z534⟩,⟨Z1357,Z5509,Z1357,Z1357⟩,⟨Z2189,Z7265,Z2189,Z2189⟩,Z3333⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4940 u84 84),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1475 29),(R Z5672 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),(R Z7495 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4968,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5732,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2435,Z7517,Z2435,Z2435⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4054,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1111,Z5224,Z1111,Z1111⟩,⟨(R u100 Z1799 100),Z6820,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2614 113),Z7615,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z4280 u84 84),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u56 Z1219 56),(R (R Z5388 u84 84) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2001,Z7087,Z2001,Z2001⟩,⟨Z2999,(R (R Z7758 u52 52) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z561,(R Z4592 u103 103),Z561,Z561⟩,⟨Z1406,(R Z5551 u103 103),Z1406,Z1406⟩,⟨Z2243,Z7320,Z2243,Z2243⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4993,Z926,Z926⟩,⟨(R u93 Z1591 93),(R (R Z5821 u103 103) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z7535,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4087,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1137,(R Z5250 u103 103),Z1137,Z1137⟩,⟨(R u100 Z1860 100),Z6848,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2750 56),(R Z7642 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z459,Z4349,Z459,Z459⟩,⟨Z1309,Z5434,Z1309,Z1309⟩,⟨(R u109 Z2115 109),(R (R Z7162 u52 52) u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7804 u52 52),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4643 u103 103) u126 126),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u60 Z1423 60),Z5589,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u100 Z2277 100),Z7350,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z983 u84 84),(R Z5029 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1653 u80 80),(R Z6687 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),(R Z7552 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4194,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1170,(R Z5286 u103 103),Z1170,Z1170⟩,⟨Z1924,(R Z6880 u64 64),Z1924,Z1924⟩,⟨Z2806,(R Z7676 u52 52),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z502 78),Z4427,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨Z2166,Z7223,Z2166,Z2166⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7839 u52 52) u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z611,Z4924,Z611,Z611⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5627 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R Z7385 u52 52),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,(R (R Z5200 u84 84) u103 103),Z1042,Z1042⟩,⟨(R Z1734 u36 36),Z6798,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2555 113),Z7574,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4228,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1195,(R (R Z5338 u84 84) u126 126),Z1195,Z1195⟩,⟨Z1969,Z6987,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R Z7711 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,(R Z4507 u126 126),Z541,Z541⟩,⟨Z1368,Z5514,Z1368,Z1368⟩,⟨Z2209,(R Z7278 u52 52),Z2209,Z2209⟩,Z3351⟩,⟨⟨Z724,(R Z4945 u84 84),Z724,Z724⟩,⟨(R u93 Z1484 93),(R Z5678 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z7501,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4973,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,(R Z5741 u126 126),Z1553,Z1553⟩,⟨(R Z2456 u64 64),Z7522,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z4062,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1119,Z5230,Z1119,Z1119⟩,⟨(R u100 Z1846 100),Z6824,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7624,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z4296 u84 84),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u72 Z1241 72),(R (R Z5401 u84 84) u126 126),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u56 Z2033 56),Z7091,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z3025 u63 63),(R Z7770 u52 52),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z565,Z4603,Z565,Z565⟩,⟨Z1410,(R Z5557 u126 126),Z1410,Z1410⟩,⟨Z2249,Z7335,Z2249,Z2249⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R Z5000 u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5838,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),(R Z7540 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4095,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1142,Z5259,Z1142,Z1142⟩,⟨(R u100 Z1865 100),Z6858,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2779,(R Z7661 u52 52),Z2779,Z2779⟩⟩,⟨⟨(R Z485 u14 14),(R Z4362 u126 126),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1321,Z5438,Z1321,Z1321⟩,⟨Z2136,(R Z7166 u64 64),Z2136,Z2136⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7810,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z583 16),Z4656,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1427,(R Z5600 u103 103),Z1427,Z1427⟩,⟨(R u100 Z2286 100),Z7370,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3528⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z988,Z5036,Z988,Z988⟩,⟨(R Z1658 u80 80),Z6752,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z7556 u52 52) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z293 78),Z4202,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1175,Z5293,Z1175,Z1175⟩,⟨Z1935,Z6948,Z1935,Z1935⟩,⟨(R u56 Z2843 56),(R Z7681 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z509,Z4444,Z509,Z509⟩,⟨Z1347,(R Z5483 u103 103),Z1347,Z1347⟩,⟨Z2181,Z7233,Z2181,Z2181⟩,⟨(R u127 Z3300 127),Z7844,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4929 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5636 u126 126),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),(R Z7391 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R (R Z5206 u84 84) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1749 100),Z6802,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2575,(R Z7582 u52 52),Z2575,Z2575⟩⟩,⟨⟨Z340,Z4236,Z340,Z340⟩,⟨Z1199,(R (R Z5350 u84 84) u126 126),Z1199,Z1199⟩,⟨Z1974,(R Z7022 u52 52),Z1974,Z1974⟩,⟨Z2946,(R Z7719 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z545,(R Z4523 u103 103),Z545,Z545⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨Z2219,(R Z7291 u64 64),Z2219,Z2219⟩,Z3357⟩,⟨⟨Z767,Z4952,Z767,Z767⟩,⟨(R u93 Z1490 93),Z5688,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z7505,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5796,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2483 u80 80),Z7526,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z4070,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,Z5238,Z1125,Z1125⟩,⟨(R u100 Z1850 100),Z6831,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2713 113),Z7633,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4323,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1266 29),Z5418,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u100 Z2067 100),Z7099,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u127 Z3043 127),Z7777,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4616 u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1414,(R (R Z5564 u103 103) u126 126),Z1414,Z1414⟩,⟨(R u60 Z2258 60),Z7339,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,Z5006,Z942,Z942⟩,⟨(R Z1628 u64 64),Z6017,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2510 113),Z7544,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4102,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1146,Z5263,Z1146,Z1146⟩,⟨(R u100 Z1869 100),Z6864,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7665,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z491 78),Z4379,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1328,Z5449,Z1328,Z1328⟩,⟨Z2150,Z7183,Z2150,Z2150⟩,⟨(R Z3182 u64 64),Z7824,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z594,Z4676,Z594,Z594⟩,⟨(R u60 Z1431 60),(R Z5606 u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2299 45),(R Z7376 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z994,(R Z5045 u126 126),Z994,Z994⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6759,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7563 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z316,Z4212,Z316,Z316⟩,⟨Z1181,(R Z5305 u126 126),Z1181,Z1181⟩,⟨Z1943,Z6952,Z1943,Z1943⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7687 u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z522,Z4452,Z522,Z522⟩,⟨Z1353,(R Z5492 u126 126),Z1353,Z1353⟩,⟨Z2185,Z7241,Z2185,Z2185⟩,⟨Z3320,(R Z7848 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4935 u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1471 29),(R Z5655 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),Z7491,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨(R u93 Z1083 93),Z5211,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1753 100),Z6810,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2590 49),Z7597,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4254 u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1203,(R Z5358 u84 84),Z1203,Z1203⟩,⟨Z1983,Z7039,Z1983,Z1983⟩,⟨Z2963,Z7725,Z2963,Z2963⟩⟩,⟨⟨Z550,Z4531,Z550,Z550⟩,⟨Z1392,Z5527,Z1392,Z1392⟩,⟨Z2235,Z7311,Z2235,Z2235⟩,Z3373⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4957,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),Z5718,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z7509,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31096 ok31096)
