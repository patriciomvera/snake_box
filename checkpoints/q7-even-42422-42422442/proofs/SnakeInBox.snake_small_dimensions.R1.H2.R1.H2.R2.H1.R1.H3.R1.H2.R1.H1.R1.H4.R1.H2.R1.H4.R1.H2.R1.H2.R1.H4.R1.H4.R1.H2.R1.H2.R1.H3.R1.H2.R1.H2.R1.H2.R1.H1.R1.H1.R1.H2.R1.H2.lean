import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s12065 : Store4 := (node (node (node (node (node (lf 57349) (lf 97926090784102505085681668) (lf 1720444884026638398) (lf 139649654702126)) (node (lf 94567463469188) (lf 16309199059) (lf 3187075) (lf 108861583835156)) (node (lf 88255274414891845003001860) (lf 1990887) (lf 12080021520) (lf 88255274414891845003001860)) (node (lf 1433773) (lf 68727597867093) (lf 95668786282536) (lf 1433773))) (node (node (lf 872488965) (lf 44535120453641) (lf 3408145) (lf 117661435084876)) (node (lf 1224988445433233416) (lf 1108007568553951382) (lf 548894) (lf 108862791794726)) (node (lf 8486322024707362447522) (lf 15369543845) (lf 16643981328) (lf 8486322024707362447522)) (node (lf 134702322573477) (lf 139104664330421) (lf 9371729710346070769708) (lf 134702322573477))) (node (node (lf 2617368583) (lf 1044949476249747592) (lf 3309861) (lf 76974940848136)) (node (lf 1237015) (lf 8389402717) (lf 94560953024528) (lf 127556637229126)) (node (lf 11342749833) (lf 136904835899593) (lf 11543085086) (lf 11342749833)) (node (lf 135252212596886) (lf 140204444672183) (lf 112161729380396) (lf 135252212596886))) (node (node (lf 13490004103) (lf 7449747471) (lf 3342661) (lf 91268860657676)) (node (lf 156134677839884) (lf 6376054815) (lf 1144006672784883728) (lf 156134677839884)) (node (lf 11611234445) (lf 139104127590573) (lf 14227767326) (lf 11611234445)) (node (lf 499757) (lf 136905775554793) (lf 9150404811357684154414) (lf 499757)))) (node (node (node (lf 1106053) (lf 125908377247941) (lf 17114710238) (lf 12080382004)) (node (lf 1171471) (lf 1098999269653364932) (lf 3416479) (lf 1228822)) (node (lf 125906229502117) (lf 8929278100447367282850) (lf 1116992771199516688) (lf 125906229502117)) (node (lf 1466419) (lf 136905641320661) (lf 954855486422417448) (lf 1466419))) (node (node (lf 9463472261) (lf 57729259970569) (lf 3277079) (lf 1144030862041153620)) (node (lf 1543675923) (lf 761931) (lf 94568939520044) (lf 130853024677926)) (node (lf 1384489) (lf 16577798375) (lf 783718697226534942) (lf 1384489)) (node (lf 134152566751396) (lf 9298276040563618382004) (lf 9297969755648862617644) (lf 134152566751396))) (node (node (lf 13355786375) (lf 59928820162573) (lf 3391789) (lf 78074452492296)) (node (lf 47832447049751) (lf 8389369933) (lf 116553869934608) (lf 1704016)) (node (lf 11611234443) (lf 1049465172316979368) (lf 819750793317302302) (lf 11611234443)) (node (lf 8120623145) (lf 140204310421719) (lf 117659287601196) (lf 8120623145))) (node (node (lf 11476770955) (lf 1712209) (lf 3375457) (lf 127552744914956)) (node (lf 1288081172555022350) (lf 17114587351) (lf 954857684640038928) (lf 1288081172555022350)) (node (lf 130303739076749) (lf 1957999) (lf 786462) (lf 130303739076749)) (node (lf 4228309023) (lf 16712106216) (lf 112161863598126) (lf 4228309023)))) (node (node (node (lf 1138823) (lf 963880284776317062) (lf 3326211) (lf 954863183003811894)) (node (lf 2080497671) (lf 9003002017000365523092) (lf 3383707) (lf 108862657576996)) (node (lf 8412526040113556504708) (lf 15906709733) (lf 13690830864) (lf 8412526040113556504708)) (node (lf 12282388627) (lf 139104933028069) (lf 1144006672785342504) (lf 12282388627))) (node (node (lf 11074183301) (lf 128107132035271) (lf 3473693) (lf 136353804124246)) (node (lf 5704425491) (lf 1810635) (lf 819750793317302307) (lf 108864805060676)) (node (lf 7046766631) (lf 16040911047) (lf 1144006672784883742) (lf 7046766631)) (node (lf 1499191) (lf 69827109511255) (lf 7896026213243641315372) (lf 1499191))) (node (node (lf 13356032135) (lf 130305886822541) (lf 3424565) (lf 107761266884616)) (node (lf 12282159239) (lf 16980353237) (lf 139646432690192) (lf 1900648)) (node (lf 15771984011) (lf 16040943787) (lf 1135002771930857502) (lf 15771984011)) (node (lf 516139) (lf 140204310323383) (lf 1135001672419639340) (lf 516139))) (node (node (lf 1140957195) (lf 5436416017) (lf 3514795) (lf 7674593210272011567118)) (node (lf 319523) (lf 1585320401457348688) (lf 1144008871808172048) (lf 319523)) (node (lf 11142328850567594852366) (lf 139654017663206) (lf 16912449566) (lf 11142328850567594852366)) (node (lf 8523341855) (lf 139104664527069) (lf 117659421818926) (lf 8523341855)))) (node (node (node (lf 1204363) (lf 44535120453701) (lf 3514795) (lf 13422559304)) (node (lf 11678113926) (lf 122609976533143) (lf 94560953065488) (lf 1343524)) (node (lf 100617059360903) (lf 16443613413) (lf 14227767312) (lf 100617059360903)) (node (lf 3557072917) (lf 136905641205941) (lf 7379481350381815316524) (lf 3557072917))) (node (node (lf 1543577607) (lf 128107132035209) (lf 3408159) (lf 16912449632)) (node (lf 12147925139) (lf 122060556353738) (lf 1335392) (lf 1605700)) (node (lf 11342766245) (lf 15503777959) (lf 918828887084204062) (lf 11342766245)) (node (lf 135801968418983) (lf 136905775538391) (lf 9297978762848117375020) (lf 135801968418983))) (node (node (lf 40133315338247) (lf 8707854109071898132620) (lf 3350935) (lf 127552476479496)) (node (lf 1237141) (lf 794719) (lf 954855485616750608) (lf 1237141)) (node (lf 11068532857727317475340) (lf 139104127639757) (lf 100062001020958) (lf 11068532857727317475340)) (node (lf 1458346) (lf 9150697582724241866934) (lf 810743596881182766) (lf 1458346))) (node (node (lf 42334217707533) (lf 1712332) (lf 3342697) (lf 108861181181966)) (node (lf 1466531) (lf 1925349) (lf 963865983540641808) (lf 1466531)) (node (lf 11745419407) (lf 16577896691) (lf 774711501327269928) (lf 11745419407)) (node (lf 1614019) (lf 16980476124) (lf 11677728814) (lf 1614019))))) (node (node (node (node (lf 286727) (lf 97926681079912863791333380) (lf 140204310388959) (lf 9372062977818008420398)) (node (lf 112161729912970) (lf 16309215443) (lf 3219847) (lf 90170020102166)) (node (lf 99517413531813) (lf 1892547) (lf 918834384642424848) (lf 99517413531813)) (node (lf 1433769) (lf 68727597867061) (lf 819747497601056808) (lf 1433769))) (node (node (lf 1409392645) (lf 57729259986953) (lf 3457297) (lf 13690994764)) (node (lf 1225023080250851340) (lf 1108003719927611542) (lf 1597470) (lf 114360350015526)) (node (lf 8486285992611741450374) (lf 7449944167) (lf 16912449552) (lf 8486285992611741450374)) (node (lf 134702322573461) (lf 134705544077493) (lf 7379508371979579588652) (lf 134702322573461))) (node (node (lf 2617434119) (lf 15772262603) (lf 3326245) (lf 6051171642093026263048)) (node (lf 30238650327059) (lf 794717) (lf 95660598870032) (lf 1622086)) (node (lf 128104447385737) (lf 136904835670185) (lf 1116987273641295902) (lf 128104447385737)) (node (lf 135252212498582) (lf 136905775440087) (lf 9371864818334892130348) (lf 135252212498582))) (node (node (lf 13490004101) (lf 7449698319) (lf 3457359) (lf 114358605185036)) (node (lf 156136825651220) (lf 1040479) (lf 810742494416699408) (lf 156136825651220)) (node (lf 11611185293) (lf 139104127393965) (lf 117654187327518) (lf 11611185293)) (node (lf 8389107757) (lf 136905708437736) (lf 9297978763947629002798) (lf 8389107757)))) (node (node (node (lf 1138821) (lf 8412670170696942895236) (lf 140204243271902) (lf 1116991671688233012)) (node (lf 25840603766799) (lf 990909030104334484) (lf 3506557) (lf 91270471270436)) (node (lf 125905692565637) (lf 7047258181) (lf 1135007169977434128) (lf 125905692565637)) (node (lf 12282405043) (lf 136905641320629) (lf 116559507521576) (lf 12282405043))) (node (node (lf 11074084997) (lf 57729796874249) (lf 3375389) (lf 14362083414)) (node (lf 945853788350218387) (lf 1558297154291384394) (lf 107213927219244) (lf 135251071254566)) (node (lf 2751782949) (lf 15638257863) (lf 819747494782369822) (lf 2751782949)) (node (lf 134152566751380) (lf 9150688575524852891828) (lf 9371756731943835041836) (lf 134152566751380))) (node (node (lf 10134610055) (lf 59928551661581) (lf 3457325) (lf 90169080578056)) (node (lf 10256777044238822162438) (lf 761933) (lf 245776) (lf 127557308317776)) (node (lf 15772000427) (lf 1117020816129196200) (lf 963865983540641822) (lf 15772000427)) (node (lf 8120606761) (lf 140204310421687) (lf 9371909854331165917228) (lf 8120606761))) (node (node (lf 13624270987) (lf 6510223437) (lf 3408225) (lf 81373390077966)) (node (lf 1288081174635470870) (lf 1585320401457348688) (lf 11543085072) (lf 1288081174635470870)) (node (lf 1062944631225090188) (lf 8523735087) (lf 136347495694366) (lf 1062944631225090188)) (node (lf 8523341879) (lf 2072701) (lf 9371864819434403758126) (lf 8523341879)))) (node (node (node (lf 1204359) (lf 1035937878814244998) (lf 3350935) (lf 12214599734)) (node (lf 3154370575) (lf 1098999269653250196) (lf 3408255) (lf 8781541981979301953572)) (node (lf 30239724216359) (lf 16443580645) (lf 1117004865827602448) (lf 30239724216359)) (node (lf 8929043885775664726162) (lf 139104933028053) (lf 136350717116456) (lf 8929043885775664726162))) (node (node (lf 13221798021) (lf 114912455614601) (lf 3490077) (lf 138552827412566)) (node (lf 3556941829) (lf 1827027) (lf 13087653934) (lf 114362363281476)) (node (lf 2751766537) (lf 16040911015) (lf 783720896249823262) (lf 2751766537)) (node (lf 3691307031) (lf 69827109511223) (lf 819749696624312364) (lf 3691307031))) (node (node (lf 7305658333200028598407) (lf 8707854109071898132676) (lf 3359035) (lf 108860778528776)) (node (lf 14429642887) (lf 16980353229) (lf 819747494782369808) (lf 14429642887)) (node (lf 59926403964941) (lf 1071986469458493610) (lf 1144009971319816222) (lf 59926403964941)) (node (lf 417835) (lf 140204310192311) (lf 138550008840236) (lf 417835))) (node (node (lf 3020005387) (lf 6510223377) (lf 3539297) (lf 91268994875406)) (node (lf 1351843) (lf 193520556818512) (lf 819750793317302288) (lf 1351843)) (node (lf 11745452199) (lf 131407344877742) (lf 17046683678) (lf 11745452199)) (node (lf 565315) (lf 139104597410012) (lf 9150548926545760272430) (lf 565315)))) (node (node (node (lf 1335435) (lf 57729259987013) (lf 3383707) (lf 139651399532616)) (node (lf 9346855575561) (lf 135804116066455) (lf 286736) (lf 127554355527716)) (node (lf 127005875364007) (lf 15906676901) (lf 1135023662652096528) (lf 127005875364007)) (node (lf 7852171285) (lf 136905641074869) (lf 7895990184446622285868) (lf 7852171285))) (node (node (lf 2617319431) (lf 1044949476249747652) (lf 3473695) (lf 17046683744)) (node (lf 12147925125) (lf 1810525) (lf 786499) (lf 127556503011396)) (node (lf 11342766217) (lf 13282128667113555558440) (lf 954857684640038942) (lf 11342766217)) (node (lf 135801968320663) (lf 136905775538359) (lf 9298059827641410191404) (lf 135801968320663))) (node (node (lf 9740205152082650513412) (lf 8707854107422429315212) (lf 3547567) (lf 1114120)) (node (lf 1237129) (lf 8523620447) (lf 11274616848) (lf 1237129)) (node (lf 11068532865973856059404) (lf 139104127639725) (lf 12214255646) (lf 11068532865973856059404)) (node (lf 4094074925) (lf 8121147509) (lf 98967723868206) (lf 4094074925))) (node (node (lf 3020005381) (lf 1712328) (lf 3285391) (lf 114358739402766)) (node (lf 1351717) (lf 1990885) (lf 11677319184) (lf 1351717)) (node (lf 16040452263) (lf 16443662515) (lf 9150359772062875484200) (lf 16040452263)) (node (lf 1630403) (lf 139104597410012) (lf 1116988373153349678) (lf 1630403))))) (node (node (node (node (lf 548871) (lf 117111747322053) (lf 17114775790) (lf 9372080992216517935150)) (node (lf 918828891447050372) (lf 14430134419) (lf 3375485) (lf 108861718052886)) (node (lf 99517145063557) (lf 1990891) (lf 954863182198259728) (lf 99517145063557)) (node (lf 1417385) (lf 68727329169461) (lf 100066832859176) (lf 1417385))) (node (node (lf 2483200005) (lf 57729796874309) (lf 3178773) (lf 1117004865827766348)) (node (lf 1225023080250851336) (lf 1108007568553853078) (lf 918841537910636588) (lf 114360350015526)) (node (lf 8486322021408760414342) (lf 7047274535) (lf 17046683664) (lf 8486322021408760414342)) (node (lf 134702322458773) (lf 9298276040563618513108) (lf 7896017206044386557996) (lf 134702322458773))) (node (node (lf 9597689991) (lf 13758980235) (lf 3162407) (lf 7674485120582419595272)) (node (lf 30238650327047) (lf 8389369941) (lf 100059182252048) (lf 127557308317776)) (node (lf 15637749897) (lf 1117020816129425608) (lf 1135001672419213342) (lf 15637749897)) (node (lf 3691421737) (lf 136905775440055) (lf 954857685445673004) (lf 3691421737))) (node (node (lf 900812293645844612) (lf 7449665551) (lf 3391835) (lf 114358605185036)) (node (lf 156136825651212) (lf 778271) (lf 819749693805658128) (lf 156136825651212)) (node (lf 15906218149) (lf 1135037413930598572) (lf 14362001438) (lf 15906218149)) (node (lf 1024061) (lf 16712122612) (lf 9371765740242601426990) (lf 1024061)))) (node (node (node (lf 1204357) (lf 127008023060679) (lf 3162371) (lf 1135006070466150452)) (node (lf 2080514063) (lf 1098999269653364884) (lf 3539325) (lf 91270471270436)) (node (lf 8412490009117514285188) (lf 7047258149) (lf 13422362640) (lf 8412490009117514285188)) (node (lf 12148170899) (lf 139104664576213) (lf 117659019165736) (lf 12148170899))) (node (node (lf 10000375941) (lf 114912455614661) (lf 3391773) (lf 1117010363385905238)) (node (lf 1220629) (lf 1827037) (lf 13087637548) (lf 1359910)) (node (lf 22542605918217) (lf 15638257831) (lf 92365419511838) (lf 22542605918217)) (node (lf 1098977826827436180) (lf 9298276040562678857908) (lf 7379517379178834346028) (lf 1098977826827436180))) (node (node (lf 11208351879) (lf 130305886871749) (lf 3359023) (lf 91268592222216)) (node (lf 12282159251) (lf 1024093) (lf 136347495153680) (lf 129756331606096)) (node (lf 11745452171) (lf 1117020815994978472) (lf 95663954444318) (lf 11745452171)) (node (lf 516157) (lf 135805995245751) (lf 11543511084) (lf 516157))) (node (node (lf 909820592747806859) (lf 5436448785) (lf 3473761) (lf 90169483231246)) (node (lf 1288081174635470862) (lf 1585320401457348688) (lf 1116987273641295888) (lf 1288081174635470862)) (node (lf 61026049810447) (lf 140203773485231) (lf 139646433230878) (lf 61026049810447)) (node (lf 4228243487) (lf 1711436585662906428) (lf 116559910174766) (lf 4228243487)))) (node (node (node (lf 1335431) (lf 1035945575395639430) (lf 3416479) (lf 1135007169977778230)) (node (lf 9597698182) (lf 1761367) (lf 3473791) (lf 114360215797796)) (node (lf 88859811120682653817520134) (lf 15638241477) (lf 1135019264605519888) (lf 88859811120682653817520134)) (node (lf 1482805) (lf 139104933028021) (lf 139649252048936) (lf 1482805))) (node (node (lf 1105927) (lf 128106595147913) (lf 3522845) (lf 139652339056726)) (node (lf 5704687637) (lf 1827019) (lf 13423370312) (lf 114362363281476)) (node (lf 7046766629) (lf 16577781959) (lf 810742494416699422) (lf 7046766629)) (node (lf 7986405399) (lf 69826975031351) (lf 100067101294636) (lf 7986405399))) (node (node (lf 1122313) (lf 8117504253868195217548) (lf 3391803) (lf 114358336749576)) (node (lf 14429905047) (lf 1826911) (lf 900812289282998288) (lf 14429905047)) (node (lf 59926403915789) (lf 1941613) (lf 98962489376798) (lf 59926403915789)) (node (lf 1414164371881738282) (lf 135805189939383) (lf 9372062976718496792620) (lf 1414164371881738282))) (node (node (lf 3020038157) (lf 53331750395921) (lf 3178857) (lf 91268994875406)) (node (lf 1368227) (lf 193520556802128) (lf 918829986595848208) (lf 1368227)) (node (lf 11745452175) (lf 139654017663150) (lf 7379472340983537303592) (lf 11745452175)) (node (lf 614467) (lf 16980541676) (lf 9298122879135705120814) (lf 614467)))) (node (node (node (lf 1597579) (lf 40136939708425) (lf 3326217) (lf 954875277631717452)) (node (lf 44531361898505) (lf 1108007568553951430) (lf 1597456) (lf 107763280150566)) (node (lf 127005338427527) (lf 16443547845) (lf 14362001424) (lf 127005338427527)) (node (lf 93091568025196665124454420) (lf 139104664461525) (lf 95669054717996) (lf 93091568025196665124454420))) (node (node (lf 4764803079) (lf 936859236700815496) (lf 3490079) (lf 1135043453861691488)) (node (lf 14295670933) (lf 6510321749) (lf 1597536) (lf 114362497499206)) (node (lf 15637749927) (lf 108807751456828358694338600) (lf 963864884028997662) (lf 15637749927)) (node (lf 100617260679318) (lf 140204444672231) (lf 9371846803936382615596) (lf 100617260679318))) (node (node (lf 9740205152083120300038) (lf 8707854109071898083468) (lf 3195205) (lf 127552476479496)) (node (lf 1220745) (lf 6510338079) (lf 1116985074618007568) (lf 1220745)) (node (lf 11068532865973856010252) (lf 130307900154029) (lf 13690830878) (lf 11068532865973856010252)) (node (lf 499765) (lf 8121147497) (lf 7822239238048180518958) (lf 499765))) (node (node (lf 5167751181) (lf 5839167571) (lf 3482023) (lf 114358739402766)) (node (lf 29140078370853) (lf 1876163) (lf 1135002771930857488) (lf 29140078370853)) (node (lf 16040452239) (lf 1108019665060905138) (lf 9297933724652820332584) (lf 16040452239)) (node (lf 1663171) (lf 2089087) (lf 136351119769646) (lf 1663171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112713432342661) (lf 17114775774) (lf 963869282746941492)) (node (lf 112161729912964) (lf 1744981) (lf 3391869) (lf 114359276273686)) (node (lf 99517413499013) (lf 1925315) (lf 12214255632) (lf 99517413499013)) (node (lf 11678351528) (lf 139104933028083) (lf 9150404808059149271080) (lf 11678351528))) (node (node (lf 4630814725) (lf 44535120437257) (lf 3277077) (lf 14227865684)) (node (lf 1225023080250834952) (lf 778333) (lf 963864884028997667) (lf 127554489745446)) (node (lf 8486322024707295297670) (lf 16040927463) (lf 774711497837576222) (lf 8486322024707295297670)) (node (lf 99517749035156) (lf 9298276040563618513076) (lf 98967589650476) (lf 99517749035156))) (node (node (lf 11208302727) (lf 1679437) (lf 3375405) (lf 8559928836122088685576)) (node (lf 47830836371463) (lf 761941) (lf 112155286552592) (lf 134154378182736)) (node (lf 3154485291) (lf 1117020816129425576) (lf 1144008871808172062) (lf 3154485291)) (node (lf 8120623157) (lf 136905775308983) (lf 116559775957036) (lf 8120623157))) (node (node (lf 1006739467) (lf 12322920488879407054862) (lf 3318163) (lf 1146892)) (node (lf 1288063580368977934) (lf 8523603999) (lf 900814488306286608) (lf 1288063580368977934)) (node (lf 15906218125) (lf 1067481769849749676) (lf 1144031961552699422) (lf 15906218125)) (node (lf 4228309039) (lf 16712122600) (lf 109962840309806) (lf 4228309039)))) (node (node (node (lf 1597573) (lf 127008023044231) (lf 3260675) (lf 1144013269855109172)) (node (lf 3154255887) (lf 1098995421161226388) (lf 3359103) (lf 107763145932836)) (node (lf 8412526037914533249156) (lf 6778560549) (lf 954875276826345488) (lf 8412526037914533249156)) (node (lf 16308936883) (lf 139104664576181) (lf 11275075624) (lf 16308936883))) (node (node (lf 11074117765) (lf 110514274869385) (lf 3440925) (lf 1144031961552781398)) (node (lf 3556941843) (lf 1810643) (lf 1144008871808172067) (lf 127554489745446)) (node (lf 2751782921) (lf 16577847527) (lf 11274616862) (lf 2751782921)) (node (lf 134152566636692) (lf 2023543) (lf 7822239236948668891180) (lf 134152566636692))) (node (node (lf 11208417415) (lf 130306155323533) (lf 3408175) (lf 107761266884616)) (node (lf 14429642899) (lf 14832804045) (lf 138546786844688) (lf 130855843250256)) (node (lf 15772016811) (lf 16040960235) (lf 11677319198) (lf 15772016811)) (node (lf 499755) (lf 140204310323415) (lf 1116987273641721900) (lf 499755))) (node (node (lf 1155085) (lf 6510223433) (lf 3490145) (lf 8560027918612425900046)) (node (lf 303139) (lf 193520556818524) (lf 1135001672419213328) (lf 303139)) (node (lf 11142112669538808283150) (lf 140203773452463) (lf 16643981342) (lf 11142112669538808283150)) (node (lf 8523341871) (lf 1711436585126035516) (lf 963865984212058158) (lf 8523341871)))) (node (node (node (lf 1597575) (lf 1646665) (lf 3482023) (lf 1144014369366736950)) (node (lf 11678113930) (lf 118211661586583) (lf 3506559) (lf 127554355527716)) (node (lf 100616656707719) (lf 15638241445) (lf 1144026463994478608) (lf 100616656707719)) (node (lf 29140480991253) (lf 136905641205973) (lf 6715398563727063498796) (lf 29140480991253))) (node (node (lf 1006706695) (lf 128107132035269) (lf 3359007) (lf 16643981408)) (node (lf 10182981059645083369476) (lf 1728715) (lf 13691805772) (lf 127556503011396)) (node (lf 7046766601) (lf 16577781927) (lf 900814488306286622) (lf 7046766601)) (node (lf 30239992635415) (lf 140204444672243) (lf 9150404810258172526636) (lf 30239992635415))) (node (node (lf 22541129293831) (lf 8707800064226900869260) (lf 3522875) (lf 114358336749576)) (node (lf 963870385950048390) (lf 6510338135) (lf 918826688060915728) (lf 963870385950048390)) (node (lf 11068316684945203691532) (lf 68726792233005) (lf 12080021534) (lf 11068316684945203691532)) (node (lf 1466539) (lf 9372063017957968363734) (lf 9372080991117006307372) (lf 1466539))) (node (node (lf 5167521805) (lf 53331750363153) (lf 3211625) (lf 107761669537806)) (node (lf 1400995) (lf 1892581) (lf 954858784151683088) (lf 1400995)) (node (lf 16040452267) (lf 139654017630382) (lf 7822194198753371848744) (lf 16040452267)) (node (lf 680003) (lf 16980541660) (lf 9371909855430677545006) (lf 680003)))) (node (node (node (lf 7158066364012550996100) (lf 57729796874311) (lf 3375377) (lf 116561923440716)) (node (lf 44531361882121) (lf 999917328870719638) (lf 138546786885648) (lf 108862791794726)) (node (lf 6715398561535624495238) (lf 16443547813) (lf 786448) (lf 6715398561535624495238)) (node (lf 99517816152213) (lf 139104664461493) (lf 9297942734051098345516) (lf 99517816152213))) (node (node (lf 1543626759) (lf 1044945627757707400) (lf 3178789) (lf 1144050653250650208)) (node (lf 954862087049461892) (lf 6510321741) (lf 92361661333520) (lf 114362497499206)) (node (lf 128104447402121) (lf 136904835915977) (lf 94564442800158) (lf 128104447402121)) (node (lf 135252212596902) (lf 140204444672215) (lf 918828888426643500) (lf 135252212596902))) (node (node (lf 9740205152083120300036) (lf 5436399631) (lf 3293509) (lf 78074720927756)) (node (lf 10067542152) (lf 8523604055) (lf 1134999473395925008) (lf 10067542152)) (node (lf 11611234469) (lf 139104127590605) (lf 116554675683358) (lf 11611234469)) (node (lf 8389107765) (lf 8121131113) (lf 100067235512366) (lf 8389107765))) (node (node (lf 112711552835723) (lf 14430150867) (lf 3449251) (lf 127552879132686)) (node (lf 88255274378863047984037892) (lf 1925351) (lf 1144009971319816208) (lf 88255274378863047984037892)) (node (lf 1071952929991475342) (lf 2007157) (lf 6715398561528040243240) (lf 1071952929991475342)) (node (lf 1728707) (lf 1720444884563509310) (lf 138550143057966) (lf 1728707))))))
set_option maxRecDepth 524288 in
private def p12065 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x69a088c31f02210efe1df82e9080d11f61e9847c89030cdc09040ab850a02aa23fc04d023d11f606a81c0880307c4173840088f70ba4204445b815a116a23cc3c1080d0ece16d83b288eb0e541fb4119823206f2232c2df08c911c61bf8428870b077c1c283ec88df062c0d5446786660482232c3b107fd118e18d810e88b70dfc0d5445983e2123c1ff445786d61002133c40108c6099a22ac2c507020fb2227c38108510ed61da83fe87670ecc1ff435381820ebc0e0434980fa1502190c31700b700ac08640018002016a187c44f02e1082e017810c80070c84105400180060002105c033041502661878098846f08dc1a4424384860d4a228c18b03810ce619c812288970c7c0874443817a1b521f0c0cf01550dd618b810c86770c84087425d8642043212bc25705620972020c0410cd90c961c3830885570bbc155846a8617062c0d3425f866e048a117c14f0611010602080470d2a04ec2218483067506ee371809e81e30c9c1888346808319b4020825f0d290126189832907c20d1a020c049008208d434840418cda114434580410cd9010e02181ba8083112c0208049045e085c34b80f10366036c34140f18d1e0c94078837508ea0c2a1bcc32907c20de2229c28b056e0952024c66d0092114634a825f0d21112e34b81310d15012602484948677097c1308692848b0914036430b86160cea221c17b0666048a213c427000d10fe16182ee86470784369420186220c8a077c1f901dd07ce0f98200886b116c21a442388e211ba0f3c45903cd107622c841c882311f4211440f88fe1142155c4890555075624481d4881b120420642ab88ca0aaa0eac45503a9001e2078006881b103400341e78822001a079c0f303cd015e1728056804b04d4012412381ea048a090c0f5024104460798110821f03cc087410d81e6043208fc0f5023d064e07c81928853079421f4115809e0452093c051024d104e16986dc875b09fc14e41a3834607620ddc1310759045607a81bb0a5103c60788114875b03c419283ac851b0b3c146403785b600da1efc49108a607521eec17703b10de61bc83d680bb0c4402e429781ea0a5a149c3c703850a3e14782af0525082e0fc820a876f0adc15a829c875b06cc08a4161865a0d1a092c3b7061101a60dc81d880bf03d4092402d805a01a40b0808080bb0d3c1b3400180ba000402f43a9869e0dca1c1c32706e50cf60a781d8864704f41a342a588d60bb2151c2a305660a92186c27f054103be1bc831d06110096077802484230e940c78210857311ec214429b87fe0a6621e80ea852f0144233422d855a101a10ac3c1080908461d682fb0751080e23e844a83cf0c8408841b18d8a0f7c363414986f20eaa080c1d508b6115a07bc0f70292007a00ac015061103fe0c581d8813f0c9c1a3409983e6080a012c199061a0094080408787420fda041c0830016021a035c2cf040a095202cc2e907a6101a02bc1ed012603b201ec39d071a0c2201dc2d307f100e61fb83f906f20c64184403785e200d6200801b886611a2001c00300721a22002c2310695000e001803b007a1a84001833d006a05e404c4003800a027c01d86a3000a00ec01b8673000a07ec0d8809f00ae00e401d8037006a004403580ff0006060c00d8215066a1a9c1ee86aa803703540f3852b05760b942c18019883603a2001c035012a006c00c800b002205f407f800503f606c402b805900760a5c14c82150422035c17b8335045a06fc0c5810f0d521a9c34e80030d150a6601a80ff053603541f38586852f060c0084213831606fa0f3c299052e0ae2002c0050672079a002c005013e00dc01a8213024d079e0fd803501aa0852002c339000a0c8c0f34005867207ec01a821506460ce402b8059006e035407a8035024a0364002432382f20042109c1790cf5079e01b8035042608b433b41b18362079c1918011067b00f401b8678864700d4093803b006e004433940ff846201e6195821280070c8c185800300020e0c19e807908f203fc2098442888305cc0ec400580ee04e433580050cd901ae0358094886f110421b449583f60842109c1fb0425079e02b809f03ce01d401b8039092900160cc80048a4f1bac21b44958302149c0c1857901ce0b0c16e841b883610da231c49508c5079e02b81e68a530cdc09241e780ea07a40f386e90a66061429446e980ea1ba2375c49108d11ba60f485268dcf0b3c14546e583f60852293c1810306149a241c1fb06720852093c0f50672049a1c1c3230705109e23d842688ef18e41b185cc88cf0ce4092445f8db211aa224c4890891106e20d846905e11176243846a888312442424005800a000c000830f0406040422f8467088110b62358415882a10b40714383800a00041858203067a11742418476869b0e0c0ef83ec86970d2c17b834c8dc70bdc17c83708dc3106424546db83ba1b6a36fc0f701f2076236ec36307f51b6e166838307d9105e20b842301451b66244842c83ff07f40ff82b88daf02b41bf828c888b0b34071443f859a0fb21bbc43f06eb1204222409786ea0bfc1bb4011812e004404c449588fa1252226c49108991b5613f828c890f12242434497892210da247c0ed087b125c238843c886712442474419883210ca369c07501ca0bd6051842d09121082179c2d905e10a9e17a82a705e5) (ReplayFast.packedGroup 6 0x16ce050841f0842125c36c855f0ab307c4213402d841600b40ec442581ea056c22b84250956021c2e884310822029c05086250ab215e60e4858e884b16cc2bc81c90b9d056e31d80f509560e541fb82d308ae19e41aa8087084a07842e8842b0862125c101815b03a215a4173866a85230b3c12d82b7052100ae086802b034d1936027817e895712ac31c45bf82621932255c0fb03061aa40c58569095618dc21285bf06fe0e040d580bd0c4d12ae07d818b01ea12ac382837f031618ec1a98485085112ae25581a9062e0fa2382c6fb02f60852381c09f07b30c5c18981ae860b0c1417f83d88e0309fc30cc2050dcd09c613886188df3102420282e9066e0f62377c11d003d1b1e174840a821b069c223810c8d5709fc167820505111aa631c8613084a1aa42b4461583d21b8a2e2c1e90d3916fe1b8863888af01d403b85be889b1b64241420b888e082c0d3435385ce07c424b843306a5111e0d3831f03550b8e0d4831b095503ee07a85f901f60b8c04383f507ee0d5416985cd03c201d40a385d10d8e056a1abc1ef08ad05be1e081c081f717e4171856903da10940f0814701f60d5c0c586ef0c2a05bc2b4435780ea078407a842b088e171435540fb80ea078407a81a9035603ec1ab85c485c70b8c21285f90e0215a40a383a1011605c4223842b03c201d42e8815b06aa00ea0b8c1ed092e1134076817105aa1be2380c5f9074203d417285690c7610ec369c4390d131b6437645d183c21a2430e442581ea173205bc425016d0b8e2fc82e30c7215b61bf837082df078c0f6808b028e116c215816f0c250b8e07a85d101ea14fc0f6808b06fe10a4171848486e31b4c22d43578d8e055a172c1ed03de15b2171c2e506ad099e17182668233034408c430386060c1c1b846178c7e072430b4647873e0d841fa429b85ce07c40c581bf07320ebc060829a88ff07941de4419883210d42468470883302b41efc1e508890e2e14183b90716063a1edc0db054503d60c080f48733062c0de431580de1062170c1e5059a0f7a090c1ed011610ec18a843907b6121c21440f5830a0b8407a81210316163c23f81c1066e048c00b804d008e0e62321c643026a191a1ccc18b0e060e641a38109062606a21ccc18b0296062c1cc447f8242062c3804121830a0b8409086a108fe0cb42c787038a9a192409b867e85c30b840c581bd0e0303640d3815f03b1027e1a3809f06521012170c7010bf20b843564701830a163a170c1130c250a6617081f105be032414c419f833e076237fc0ad01bd1bf632681330d19106620c809887330e641dd46fb83160f040df46f986d21022164c46709021012124c04700bd049e164824907dd047e2408127023e013c151455f8a7e1a242af46f7873602f40d746f588561a2202ec05d07d11bce1b082528de30f0411683f68ddf022c0b741ff83fe00e22e2c0ad017a038c07082c700ea1712308c5b30d121842376c5cd0d12189a375c0bb034d115e171845686a70c841a980ea8dd30abc15b825a8d57055c07d81ae8d4703e435543df87de1b8404c414b829607621ccc109073206a20b7c497089a05bc1ef443b85ce1a8a20bc41708751b8e0c483de8dbb07b40764687859a079436980e283671a940d986868d53023417286a88d17022c0f6868a8da71b8421446c7840610c235dc04f024512e60d7828f84ba0a3a1bec18b07690d0e1a183e8831f063c1be44ab835206ac018810c895312a4255830884a712e4129466b8cd615a2355c18d003d094e25e8308836f0b3c1028253051105be0b781b701cd1aa622d81e908560d5e24b80ec8597078c164835707de122c20c82ca8d270f44349422f87a20f2c36f822f03b1156604685588d4f063c0ec46a3811603b230ec3bd0c390f162fd808b0ad50bee17d82f707b106b61e281ac8c4b09b4312454d811e02342a646a1808e047a34ec08d05ca03b234bc36f06111a4e1e583088d1f052c121468b85c203b233bc36d048519ae04680ec891f032417080ea84a70adc129445b859a120a22cc205051d0f160eb816a87770eec1e2830887ff0b64247431585ce116211bc315046d0e160f082ca86430b9c1ff42df83d60b7a04cc1e50ced009e0138098858b0b141c24201865a080212ec03304b9050e0a1832081e700cc07942a183e2125c21982e707fe03ac1d780c105410b2e165866a87ff07c41ff43b583ca0b3436c848701c6116c21442df85be0ed2344c2c7090506d61738497086603ac0da83fe877b0b2c1de441d85ae10fa033c06700461072341c2ef0cf7006c1ff4679872a0fd233bc2cd01c90d8e1b1803a877b01dc0724125877a0492198c04702760192127c34f06620dc20b4c39307ed005600b8014805f00bc0b4416782ce093c0414673866605ec1d44169863605a4086466d865e0dca0bec17d0021109e17380ec86730b340f283ee80a3014419c441d884e02da1c1c08f0a9504461a78382804300c40884001883a0084000448985ba1222043c2d1010d19ae03e80e4822306940884651871e0e7c184458785b60ecc00d82ee8a570b0c24143b383d60eca294c2c30906117c177449584e60b64248c2c30906117c178448f811a09cc0768527054d1226076815d8a4e0bba0acc15d039e0562241c1e100ea0392112c227044a1972115c6b50ca208ac35d42118422)) (q (ReplayFast.packedGroup 6 0xb34175845d0851080e1ac824283ff07c423241d385ae0bba0e8c1dd01c5073e0a78676837b07a40f885e4806b0b6c01a82ee836b078c1f641a583c203920cec0bd07360a3c37b419785b60b7429840fd817203f20b8c2db05ba0b5c2b3409d81160272078c0f10985052604586dc81cf039c1784115822a0a72094c1290c9e052432c415d83c2038a0acc67b05e1055e16183228007000c0b18256825304a435b821d0d81052610d86528253088c11486b081fb0a1407e412386260c5c0d4412188ba0fb2087c65107f5041616d868280330b7400c40fd831a0f82074c2dd02ba03a2078c4f302b613e2075c25d0516069414440e78a4e03aa070c2dd02ba03aa025c30105ee0e92022c04b008a037a05fc2f10a4e03b204ec1ed0911025621182a68027004c00480be81030e2404e404d8896043c18d83f48017002c0048094808f0c5c04f40418082039c078804702ca03840948029020a0fe41fa82ad05a20c7c0a48406808f038409480e701e206040828363008e101c20282ad07f215340be8279010219cc0ac404781e2039c0708129020a0d8c0c08047059201342a68156814304ac34a404d81ce0604008404781e20104070812901ce041401483cb009a011c17c834f07f2065c1fa404781e2039c0708129020a0f441e580470de60fd2023c0f101c204a4073810507a201040c0836301fa011c008804d0806048c16882bb00520fc40ce80e10052048402a80db037a075c0b5806f0142107c21086d901ca06d40e7855502e21762091c6df03fd013607883d10796102415683f906c20d6c129404781c204a40148123008e0134090819d878a072c2aa808b0bb1048632181370241010607380e1025200a4082819d037e01040b2815f021e0fd40068387032607620abc27901020562020c0e701c204a4082818106c601042a6801104f2020434a81330c89010607880e701c204a4082819d03020b241b183bf0022153413c808102ae01020dfc36107220fd20cec36301e206041e08215045a0fe42a6801104f20204339816502b31a540abc12b0ce103f604f831306220fd2078c63b0052182407380f106c6188c0ee83bd0856125c0c085f903de0742078c24f0209039e07880e7037e0382073c24f01c2173407e80e70b9a01d4014860903ba05a431386ed016a10c42178203081e05640ab835503a60672127c12901c109361468241856e0b3c12d8259040a09ea070c58f030a0382105c3d30619081e1bd8196833b0fd41bf819c836b07740da41eb8726104a0cdc445085202b40cd41d5834e1b8416241b5834e18720b4c2d102d1051e169814681c303840c1858e81c303842e6414786be0e441f9403b85a600ec1fb835906be0c92070c0290c1217e40ea80e103da15a2070c54d028e03840da843906d215a420482d501d9075631d814705ca038421c81d1887615a20dac147061e038603a80e0832f0b441d540e183c21b6422481d501c2065c0ab419b86fe1b5207cc1e501f10416073858e81f707c434e40f5862e043a073c63901ce06042e680f101fa116c21882030856125c03a81e502ae074434e856881cf18e407a80f101ce17e402c81df0ad2041431540e781ea03c42fc80fb05ca077c2b481b5088a069c0cd80e7086e10a20e0c3c701aa0a4c02882a2837f072c31b41b585ca10ac21a8497091a0b142b480e781161a2c21d80ed01ce18bc16a80c10c520f1c1864121826619ba07dc02901f618340e5863c81f7079409081cb0bf60f142b5863f05ca03ec213412180521764307860b024215520d3c1dd058e02d4071415b83d2123a07ac0f50b1d00ce019833a81eb03d430941058d1603ee21c80f98db2121c222819b085103d601481c50c1103c60148608813b0e5c184408986da1a5a040c26d0c4500a607d84ab01ea00a40c18089031602041fb839f08820e640df80d9045e003c08640898ad2184c07a84ab010e1b4c2e24081855a0f74204402981f6060c0144069803a003c040402f820a1baa014c63b01ea03ec2558029031600bc171838f073e02741ac806900ea0222034c0fb01ea062c034802d0c82110414d8661025e14b2051c2e703e203aa04ec33d06cd00be07a84ab005e00ec22b402f895600ec01740898a7e12a408d829a80d3062c10580bb01b202040de81c1029a01a2017c0f5095600a40ad80fb0106062c01683f5071e11041cc81bf01b203540d383d706f2097419a823f04f209c433140298c7612ac0ad8029011200ec1f5847700ea12ac1f5815b0052022401d8477010e00bc04e8137025e19a41008660813b160c296858903d606d437a402f82b612ac014808900760d7c02a802f0b1e04dc09781330dfa058434d40898112185c2c8408981ea115c04184ab010e157c04e8089014618942bc8612813b09e4332809d0cbd00a631d84ab07d6109401d847700ea03d4255815b084a00ec16983f701f6021c2d980890052094407c81d7031a157c053826904e2173c0bf8303049e03c411d824d040e01b400f80610481173e1ac835f052e058411d81f9049a081c328806d0ddd157e20f84210db2157c308833183e206d2128c641005b0374015402981ea12ac043815b0b660224212803b06be03ec0b38251005a075c014817f049e03c411d8271014e1a242104029852e058411d802904e2195a014c0290661) (ReplayFast.packedGroup 6 0x195c35a83450656087205fc093017d01e61ca847504720abc15683c304da0f8c106820f00f10a6e168829a85c302f43804239847219e2166c26b0a2d08261d18208801f0b4c00742c5815a1c0215cc089029d025604a844e845b1aac20c870081ef0f0c116407f81ee01fc00f424584d6144205fc2dd017d03be077823e81ef03dc00f421b88c6086a00ac3d5079a0052112c2f50449050e04b81430d9d055e19f834102ad026e32b867d01361992116c27f01020a0c104c209045903de07b824484ef119c24086c684b7060428e823706c60b1212cc2cd0c5507ee0fd83e4824b06fc09240cb824a1012003c0cb0572001a11cc36106b6055a072c1dd01c9010e133849708d20b7415f8042846f00a431942118db211ac09d41c3863a0842062c3550dd100a6014862b038614740c082730a3a031416e8564818b0b042b282f108d6079431884910db2121c1f682c7069a129c1ef837f0b4a02b423785b103d2089c06180c500ce09620e1c62b0a3a060413982c1038605c4178846b0db2116c2e441c38582159416e82f1011a11a400c8495092e03042e285b10782070c10a422185da08820aac13b0a4e17120a4c267092e11a4170403784ee1242014c2e7006e14740a480290bde181c2b1862d0db610dc02b41498a3a0b042f8809d0ac900de28e81490c6a15940f8862b058205541398036843700cc12d41498a3a01040a48185002209cc10d82e500de163433e827b04720b241248479042a0cfc11b82ad056a0ea412d42398cea0bcc09782390c91086e04683828293159416e85f10b92086c0a442f5826e16fa179c675026219fa176c46b0db211fa175c2dd0836099a173c51d058b18ac2f8862104ea0b142b241f585ce14f20c8c1f50321019e0fa8066800f07d400341e783ea079a173c0fb0b950b9617a8098859b09d431041ef84e607ba0e1c17b03850b1e22a845d021d042608481a8856310e4249832101460a261d780c108a1049e2158469090a026409382f083eb128425d82c303e900f6168803d07e50a0e1e183b902ad07de16883f6831f0a0c0c741f583ee07d416e82aa84c30b04158834c80730b4401c4243880209842ac41b7831611f2035c205058e0dfc0db824306aa0a2403542bb872a1bc2154c08f011a153a112c65d025e1aba0f7c1ef05520892042c08508be0aea163c2cf0d0e10a4056848b062a114a0f7c1ef04e60dac01b4085857e021207ac2d3007100c601880f480731b7c01c429d8dbe0b1a146c6df0599053e36f814e84771b7c14e422b8dbe0a32007c6df001d020636f808080771b7c01d40898dbe0222114c6df0475049636f812483f71b7c0fd41f98dbe07e2077c6df01dd00f636f803c82af1b7c0ab401f8dbe007a0fec22b03fa1b2c114865685c704ac357412d8d5a1a64096865a85c30b0409d4115852e045211ec10704790646054803f081902ae0c880aa84e300cc12b420b85d2082a10fc273043d082e06a820a828b051413842d586ba1a3a001c1650005053e174840b029e0a32166c2e9051a101a163c2e9007300e4204401b854e006c0ff42c580ee022a15dc1dd0779022e133808b082d0ade0568414856311740e9429d8476101214dc3a10885080e137850c814b07a41ff401785b20294208846d002d053e0a78202852303ec293813a807300e4203428d879e0f240ab426785ba05220cdc6d9090e066a132c6d9090e0f7c36b83ec84ab06bc12e829080730cbc1fc834f007109261e083e6821f0af4177406787be019c04c40e785ba039a007c00f021d08f600786a28103003c040403b801e00ea044c00f011108ee0078692845f003c1174125801e04920fdc00f077507e6007865081ef003c07b403d801e00f201cc00f0071055e0078308803f003c00f413f865a04fc12441558be20dac31a414384ca179a09dc27305e5036e1ab843d00ad00960c58352801f003c0c084b3097a128c01282c305ba07b4076849708d212f425182dd01b5021616d804280d31134235401d826e04d4325400f801e09a40ab84bc802f0b0c178400f80d2005c0fc81fb047609540fc81fb047a050c34a830705fa0d9c00781f9003a1b34042813b02aa1992128c2510d7d095614684bc844b07bc1b5808f04cd05560aa84a482af127425184ad011a055a0fec225045501a618382fd03fa07e4034825504ae0b4c1b24025804a1272125c2790d91088613582f0843f023c0ab421b88721b64295421983160e540d5416f831605ba09dc6b50496199206dc2ed04e61272032c46b090e0b12021c27505e1005e00b84b4804b128c04584b2802f08840fc8017004a010c0a282188087085c13d402583f6088400b802502761a7a012c1fb00ca1a4400b8221028a1b0406d80dd0d0a1a0402183770049019600b81410441005e0078017042e0194110421984321acc10d86c48433087c10c86b68443085c13d81fb03f20884327865304321952110c1fb03f208840fd81f90d66087610e86bc844f0b740f480e68443089c11086b084470e041114095812a122a149c2d905dd0a3e16682ee851b09ac25b428980de0b82138c239069509b61e1829c84cb0dac30d425985ba0b0405f42538cb61b0c11086c884a319f413286ce849f09ec3644243856e0ac4144415985b60562116c2cf051106b634c81330cb5040e08181ac8447))) (q (q (ReplayFast.packedGroup 6 0x1b6429583b50af9011e04c81a509dd004e01180130aca0b0c04e851c807f0b2c1c280570a35004e0118013057e011c0098003048e020c135827906921992009c03f0046004c00183bf00f900a626684c109920b64047401380260ff4001807c8027000c00984c7043e14e2009c57305d203d404f80790586000c03f82d9002600a417840a386e215bc1c08560805311ac13f802880f30ba407a800305c2027c009c2d900f2150c009853a813f000c26784950a8901f603e8093892a132a03ec4c103de151a03cc1e305b215bc163856080ef0afc02340598a2a144c163850e804b079416e8489004a038202bc45f021d01361738056807f008c01ac2c303da0162017c273099500a616780a8800f161c0518559007e001a011c5db003f008c00f80350c0200a40178063009a0df4158404d8532177a01ac601005200bc16d82c100c6049c178846908d610cc16f837d0a9100a601782c300ee153c0318035005201340f882db0532056417883af08d2125c05180c108a2178c0b485dc806b018c13e81f105b600d42444077858600bc2a986050cf204940df807906b617ac2fb810700ee13fc2f280c901cd019e04980ee809b083c09285fe803f008c00f8185009a153c27d807d00c6177c16082d702b6125c234827305e10136011801f01fa17fa00fc01f004500a627e816909ed007e1df801f00520b5c026818700ce177c1e086fb027a0f9a033c2c102b6032421c8227090e10a41bf834300fd013629984c3024e124200fc3bf009a0b7400f8067013e17fc0b482bb0bb9027e161815b019210e411386d9012603bc09284fd0906167a00fc2bd009a0b741df8067083a007c23584fd089a167a033c5f50a3a166c0928259092101361df85510a66152c261812505ae083c2484035806a098c15540238046153c01780630582074c234849702b611ac1da818b0bbd00be2a782dd0b3a14a427d4025804a1b64235828e804b00fc03380e28047153c2ff8023005e00942f9860305320b0c0f881050bc20a240704025805e008c16e82c305de11a4219802500c607fc300402585ba0b0c1778469092e050c01280f0805f008c16e82c305de11a424b801f030a018c0268647013e056c017818b029602fc11d402f859204c42bf401f85ba0b0c1778469092e061c078818b01fe00bc08b80d901a203341858447003e04e40a882290425045e07f818b08a20e641e8811702720c2c0d480b902a207e2078c2dd01e214a42cd815b0b2d008e01185fd05360b0c16e82ef08d61b642348497052a000c0a181f10b0e04142ac80a3075e00fc06084510bba12c4003859680470b0c16e82ef08d61b6417480f500061674294838509e9001e0f081a500e6038c0118006828713fc29485a0824f09cc261412585a611d2062c099067201bc0624123890e1b640f2809907be0fbc03780ad06aa095208fc2750921042e1d8810481970b0c09d400d8dc60d4a004c00d0012035a058c18b02460d1c0b08329042500f601e81f706b20d7c1c68089047500f60e781f7007a0e741b7823a801f003c1ac835f057208ac1c7818e801f0b4c1fd81cf001e0e7c1b7814e800f02c4003403b828e00ec17f836f019504261af800e820f0e540fd40b9817202ec00f40fd8cf20e541ad812507c901e61c580788153079413240678152019a077c20f09e9033e15484fa80fb085437d807d02dd02fe33683730666084a023c26b008d02ae0a680fe814f075c0d540a18a22120c2e0406980d20a9a04bc1e5057e049a049c27509f5023e0f182c680fb0ccc35d407784ea0b3200cc07700fa13c200ac019002901fe139820280db09cc12240638006096a030c1e503350166049848880a307e41fb404783da02fa001c1810005005627f809309a1004e0f282c68007000c002c2c305b20bbc234849709f6015c26540038302041c0c282f300060014008806300c209cc03f80fd019e08e406e828500aa02ac161813b0d4211b420880a700de1b241198145053e04c415682b504350016083818505e6000c0088273011e08e4023809705aa0014028811f01aa03bc06f82a30d56097c0dc801302120052002c225025a00140b2815f02c60c5c1a381d90602028419480d501a6033c1db806d0325011e02c8277044a011c096408f8472026c0478656820f09cc13d801104a5039e17581bd01cd01360c2816502be01341fc83f503b2042c0838206809b05940af81430099055e00e865c828706841fa406d80da08f40b540f78b0e1612077c2a3066e012407740a1841a0ca4151408f82c609b2001c18100050066046808f0aa5000e00183bf012e061411c82f305aa0a0c00c827b067e0b8a00cc3bf030a08e404b82f305aa0a0c00180f707ca0e240408157065609cc1ed814280070b0c1df8097030a08e417982d50506000c134827b0462055c1dc801880070efc04b82d5050606140e0811f0006055c1dc838b046a04b40b2816304e1000e139800301421a92141c18503820f9c1f4811f05060c7c09842f3802209e41398253855219f2098c253026204d434641a183420762171c6ab05aa0202129c2e30d35050e129814285db0ce42b84235846a0f6a00cc2a301820aa400c821d843a153a11cc27304710b9e24b8469087d09b6099869484730b0c29782eb0b0108760f78572841f09d42f441fd83fa) (ReplayFast.packedGroup 6 0xee24a8520804f0b0c01c82b300761862000c2170d921a6435c8167004e03743338461035a000432d403781260b0c009802d05ba00fc165803709220bc423585110db2121c1678205008b0314054403f892a011201bc26900d601b2016c4950a1a00b40498013000e0b7416583eb006e1404288803f046e1074023c0f908d500fe16782c300c211ac10182f0805b024c16e8037008e148c04982dd006e07841618013000e0b44024804b07ee09ec101839d007e1a540cc802c80970b7401b85008093024c16e8037000e140404982dd006e14840e584da808f024c16e8037008b004c0b48522807f03cc0a081fc807702b40164019856e11aa009c03b0b8e006401d8013006b077401a4019807613040038535057a006201dc4950a32125400384cb0a02076c01ac2bd016a00b2017c2bd052100b616e842d05dd00ae2b885610aae019420e402988561b6415284970866090a012c091018e03a200ec6e90dcd006610881a68027001c2d3400982720b22003c195000e006400980090a820066003800f806a007a004c2d70a52132a003c0070012060c0ce400b803a13b2003c0070a82002c0048025001e0b7416182ef08d2001c00c85b5092e056c19885ca8033002c004800f05ba0b0c1778469000e11d40928083055e0ab433382a10032170a003c009000e002c09284cb00ea020c333402580a20862003c2dd0016001c00481250a32047c30f40078016001c16182dd0a520bbc23586d9070a04942884007804a0b74294852105ba0b0c177846b0db211a421984970a52149424d8117000d00960058009001f0e5423a803b0cf20ab402e84088013060c004400b801e002c275400f801e005e00584ca801f003c0058522801f0b0c00581e305ba0bbc23586d9090e0fbc0ae80ad034a054c0da837f08d211bc1da86150a0d002e01282c305ba0bbc23586d904e60ffc04681cd01d2005c07180c100aa1bfa004c0290012002c02482c300560b74177846908d6125c36c802d0a3a1484161804905ba0bbc275846b0db211a421983850a0e0724078800f09ad00b60ad84d309ca0e1428180cd00b603d2015c4bf099a07242624029804a0b74294802505ba10fc2348497001201242e285b4804b0b0c2a0802f00d1007616181550b6d002e00e8009032a0b0c0148287017a00b416e82ef08d61b64015818b0016127c277850b008e01f40f4807300f6038424480c3032202da005c195017a00ac0c582c305ba0bbc2358487050e002c16184e5093207a4012402d8586133c26082cb098e00b42358292805b121c238812280530074161802905ba0bbc23584730a460b7416186d9008e01bc24381e5076a0f7c19c8189031602b41aa809b005a00fc0a980590202095c0f48269020d00b6274844f09d900a6014801d803a02f4004802b031600b416e80450a5202942dc400b801606d2022c2dd05820bbc2358487017a11c425c402d8ae2007405e85410ada12e200ec01d05ba14a4004802d003a0b7402282c305de11a424b818b0b8a16e2022c01d0012029416e82c305de11ac2438529008a01260c58051005501162d7844f0b6d00762b880a30a81002e1bf84b88013002c02280090176023c0b9819f0346007410083f48013037c02280490012034c05f4049831602c407b4045808a012405e8051014d01260058045032e012404380a68093037c0c581190616035412e80b100a61b9408d83350425002e044800b0176023c0b9819f0359002e044805701be0024005827f09720e8c025812d044a03ac1a38049055a0cac1d6404b84fe04540b082ad01d60072004c009021a023c0c6804f01ad002e04d80df0112011402b800b012a034c02f812d044a0c5c0dd8347009605fa02fc29702f6017c196823f04f601fc12840958012023c02780be8113022405e8094811301140cb8088813709740e181ae81130b0c04a80ff013e12e40f282f106fe048200ec1570266007434d400b82f2002c047405780a20114058818b01be03540b8805680a704a411f80fc80a3062c08c80ab0171011606881050192011405d80d9011e027c028800f08f6020c13c817d013606cc269405181b2042417d83050112102415683f700a2068c19a814d02ea014a022c10501a2042406f810f013e0114007824a808b002417d810d0112075c0c6804501ad041608280bb017a034404a80c9011d025607f809f0b16025408e410581a2043c07f809f023a02542c58105046e09fc093847b06da0a32093c3a307b2082413c81b0823b0b6426e84910af50116022864c81a3062c08c80ab0172111c068822f021103460c581b7046e0b5c058805781ee0b0c04f80570549029e0cb80a7057a034208bc4cb03fe1492087c0c90e060892084c405080e0dbc1b682ad00a103260b986a70191041616b82c305de11a424b8104820f14241118504820b14bc0ad8584814f136429485768097012c05340ff8afa125426f40fd89aa14a42ba40f78882089207ac699026a04ac368813f0d5902fe32d80bf026e017c19686d081e313841d984d281df01b4125405381ba014c05c40e7815a01f2029c11d00a5022604481770d4d03462ca80f70b25033617b82f9021103260bd86f8805300a426740bf8d5a04bc32d409f84e6136a047c22506ea04b203ec1e10586038a03cc21704de093a02bc3b509be)) (q (ReplayFast.packedGroup 5 0x7c408585fd03d6001a006c00d00230064005c4fb01b60042001c00b000600342f480850045003600086008007000c133849708d2010c20e8620801713ec28880030a3a002c0f682dd00220a64280850703be003404b401180021492005c00b0a4614840b48501006a1462005c0030a3a000400584ff00ce006a005c2c303da000c28e80010216005424440038006001a000c00703020002004c063000d0006000801100da09e433e82a9019e144403b84ca800300241b180008013001c00e800909f600840c2801f0046002c2a780170552004a010c003046e008c13085fc8013001c00e8003046e0b5c16080210442079400882a9029209cc2ae82f108d61b64243809901c60bb4214806f015a0d541bf80250aae06bc23781030ab614bc08980090ce900960ca824d00550086001823705ae0134265401d8bfe15c429180198586027200bc273002e16040e285de802f0b0c175401388f20f0410a824907ca0444193808106a2005c0b5806f04e6004a00bc2ad056600cc018828a8027022c17285fe801b125c219800d01da05b4200400b804607542f6400781de000400e82370042005c03c82c3002600a40038019077e082c0058025045a16a40e385b8804b05542d6401d804200041618013059e00a40038025040a032c23586d9090e00ec00e80450b51007610281d101ca02b4037802d08b20c6400e40258042000403c82c30052001c2d185bb008e04ea010c01705ba000403c82c300260b3c01484ef09ce01ac102826905e211ac36c84870089006600b800100f20b0c00980290032008410282c302760b3c234846b092e1b642438045006d006601484ea800301e400982cf0052001c00085a700320a742e4401980320b7416184eb04e60084178846908d6125c36c81f5058a0742010c2910b79006616180070a6a130429e853703ba04ec00c87008003004c03c82c3059e091c01481d308d2125c2a0815b004a0fdc01c82b307f2009c345803d040a18640108273000100f62d6803d0b31009e03c80130052001c27184e703ba009a012c0070052004c161807902d2074c234843308d61b642a08247050e00fc0ff84f10b5612bc2de81d101ca009410280b3015e01c40f3846103e61ae201fc4ed0522175201dc01302d20b0c014841d08d6174c24386d9059e079404c83ef015201bc1aa8240806f13bc07d85d6805300a404982c305ba01b4178846b0db20e14050402d88b2186414083a6805300a401b8013005a001c01d84950a4614041168261046d00a604982c3006e004c016803b009200fc0f8810b092a0b0c16e851d0052039c380404983c2009a01fc4950a49) (ReplayFast.packedGroup 1 0x6000402040038a3e00060008181000d00060008003043a0012001c00f0006002c008800d001200bc2f680130bfe0b0414840138586))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12065 : (runProg 5 (evenMask 217) (s12065,get4 s12065 0) p12065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h88 h92 h96 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u28 := (R (R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108) u128 128)
  have good : Claims4 f s12065 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1734,(R (R Z3235 u61 61) u64 64),(R (R Z5583 u56 56) u120 120)⟩,⟨(R (R Z294 u72 72) u78 78),(R u109 Z2115 109),Z3866,(R (R Z7258 u44 44) u108 108)⟩,⟨Z907,(R u113 Z2512 113),(R (R (R Z4834 u56 56) u72 72) u120 120),Z907⟩,⟨(R u96 (R u88 Z1229 88) 96),Z2958,(R (R Z5336 u56 56) u120 120),(R u96 (R u88 Z1229 88) 96)⟩⟩,⟨⟨(R u1 Z36 1),Z1825,Z3393,(R (R Z5803 u56 56) u120 120)⟩,⟨(R (R Z374 u16 16) u24 24),(R Z2238 u108 108),(R (R (R Z4239 u56 56) u79 79) u120 120),(R (R Z7604 u64 64) u128 128)⟩,⟨Z984,(R u113 Z2558 113),(R (R (R Z4898 u56 56) u72 72) u120 120),Z984⟩,⟨Z1342,Z2991,Z5430,Z1342⟩⟩,⟨⟨(R u1 Z100 1),(R Z1869 u108 108),Z3495,(R (R Z6730 u64 64) u128 128)⟩,⟨Z512,(R u45 Z2332 45),(R (R Z4769 u72 72) u79 79),(R (R Z7776 u44 44) u108 108)⟩,⟨(R u88 Z1027 88),Z2668,(R (R (R Z5218 u56 56) u79 79) u120 120),(R u88 Z1027 88)⟩,⟨(R (R Z1409 u92 92) u95 95),Z3032,(R (R Z5477 u56 56) u120 120),(R (R Z1409 u92 92) u95 95)⟩⟩,⟨⟨(R u76 Z176 76),(R u39 Z1987 39),Z3641,(R (R Z6970 u64 64) u128 128)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R u45 Z2395 45),(R Z4798 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u88 Z1124 88),Z2778,(R (R (R Z5294 u56 56) u79 79) u120 120),(R u88 Z1124 88)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z3080,Z5529,(R u29 (R u14 Z1508 14) 29)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1755,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z5643 u56 56) u112 112) u120 120)⟩,⟨Z300,(R Z2183 u108 108),Z3875,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z927,(R u113 Z2521 113),(R Z4846 u72 72),Z927⟩,⟨Z1254,Z2975,(R Z5398 u112 112),Z1254⟩⟩,⟨⟨(R u65 Z62 65),Z1834,Z3427,(R Z5846 u112 112)⟩,⟨(R u1 Z408 1),(R u45 Z2299 45),(R Z4350 u112 112),(R (R Z7614 u44 44) u108 108)⟩,⟨Z989,(R u113 Z2603 113),(R Z5194 u79 79),Z989⟩,⟨(R (R Z1355 u92 92) u94 94),Z2995,Z5441,(R (R Z1355 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z118 65),Z1940,Z3528,(R (R Z6747 u64 64) u128 128)⟩,⟨Z531,(R u45 Z2337 45),(R (R Z4777 u72 72) u79 79),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128)⟩,⟨(R u93 Z1076 93),(R Z2677 u120 120),(R Z5223 u79 79),(R u93 Z1076 93)⟩,⟨(R u28 Z1422 28),Z3037,(R (R Z5495 u56 56) u120 120),(R u28 Z1422 28)⟩⟩,⟨⟨(R u65 Z226 65),Z2030,Z3758,(R (R Z7026 u64 64) u128 128)⟩,⟨(R (R Z746 u13 13) u16 16),(R u109 Z2420 109),(R Z4806 u72 72),(R (R Z746 u13 13) u16 16)⟩,⟨Z1140,Z2787,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),Z1140⟩,⟨(R u29 Z1565 29),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z5555 u56 56) u120 120),(R u29 Z1565 29)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1813 u103 103),Z3327,(R Z5688 u112 112)⟩,⟨(R u39 Z318 39),Z2187,Z3881,(R (R Z7532 u44 44) u108 108)⟩,⟨Z934,(R u113 Z2549 113),(R (R (R Z4872 u56 56) u72 72) u120 120),Z934⟩,⟨(R u93 Z1292 93),Z2983,(R Z5411 u112 112),(R u93 Z1292 93)⟩⟩,⟨⟨(R u65 Z69 65),Z1850,Z3455,(R (R Z5857 u56 56) u120 120)⟩,⟨(R u14 Z466 14),(R u109 Z2315 109),Z4373,(R (R Z7734 u44 44) u108 108)⟩,⟨(R u28 Z998 28),(R u113 Z2613 113),(R Z5207 u79 79),(R u28 Z998 28)⟩,⟨Z1360,Z3005,Z5448,Z1360⟩⟩,⟨⟨(R u65 Z130 65),Z1969,Z3566,(R (R Z6847 u64 64) u128 128)⟩,⟨(R u76 Z546 76),(R u109 Z2361 109),(R (R Z4783 u72 72) u79 79),(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128)⟩,⟨(R u93 Z1088 93),(R u113 Z2720 113),(R Z5233 u79 79),(R u93 Z1088 93)⟩,⟨(R u29 Z1474 29),Z3043,(R Z5501 u112 112),(R u29 Z1474 29)⟩⟩,⟨⟨(R u14 Z249 14),(R u39 Z2037 39),Z3763,Z7099⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z2459 u16 16) u64 64),(R Z4812 u72 72),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1172 u24 24),(R (R Z2834 u103 103) u120 120),(R (R (R Z5308 u56 56) u79 79) u120 120),(R Z1172 u24 24)⟩,⟨(R u29 Z1569 29),Z3201,(R (R Z5573 u56 56) u120 120),(R u29 Z1569 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1819,Z3337,(R (R (R Z5779 u56 56) u112 112) u120 120)⟩,⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z2233,(R Z3989 u72 72),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z979,(R u113 Z2553 113),(R (R (R Z4885 u56 56) u72 72) u120 120),Z979⟩,⟨(R u28 Z1321 28),Z2987,Z5421,(R u28 Z1321 28)⟩⟩,⟨⟨(R u1 Z90 1),Z1863,Z3462,(R (R (R Z5864 u56 56) u112 112) u120 120)⟩,⟨(R u76 Z488 76),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R Z4694 u56 56) u112 112) u120 120),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128)⟩,⟨(R u88 Z1016 88),(R u113 Z2617 113),(R Z5213 u79 79),(R u88 Z1016 88)⟩,⟨Z1401,Z3028,Z5452,Z1401⟩⟩,⟨⟨Z148,Z1974,Z3613,(R (R Z6863 u44 44) u108 108)⟩,⟨(R u80 (R u76 Z592 76) 80),(R u45 (R u39 Z2384 39) 45),(R Z4792 u72 72),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1118 u24 24),Z2768,(R (R Z5253 u79 79) u112 112),(R Z1118 u24 24)⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),Z3049,(R Z5516 u112 112),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z263,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z3800,(R (R Z7138 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2507 113),(R Z4820 u72 72),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1180 88),(R u113 Z2921 113),(R Z5322 u112 112),(R u88 Z1180 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1735,Z3254,Z5585⟩,⟨(R (R Z297 u72 72) u78 78),(R u109 Z2121 109),Z3868,(R (R Z7313 u44 44) u108 108)⟩,⟨Z920,(R u113 Z2513 113),(R Z4840 u72 72),Z920⟩,⟨(R u96 (R u88 Z1232 88) 96),Z2959,(R Z5358 u112 112),(R u96 (R u88 Z1232 88) 96)⟩⟩,⟨⟨(R u1 Z40 1),Z1828,Z3395,(R (R (R Z5807 u56 56) u112 112) u120 120)⟩,⟨(R (R Z377 u16 16) u24 24),(R Z2239 u108 108),(R (R (R Z4240 u56 56) u79 79) u120 120),(R (R Z7605 u44 44) u108 108)⟩,⟨Z985,(R u49 Z2576 49),(R (R (R Z4899 u56 56) u72 72) u120 120),Z985⟩,⟨Z1343,Z2992,Z5433,Z1343⟩⟩,⟨⟨(R u1 Z102 1),(R u109 Z1905 109),Z3496,Z6734⟩,⟨Z524,(R u45 (R u14 Z2333 14) 45),(R (R Z4770 u72 72) u79 79),(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1031,Z2674,(R Z5219 u79 79),Z1031⟩,⟨(R (R Z1411 u92 92) u95 95),Z3033,Z5480,(R (R Z1411 u92 92) u95 95)⟩⟩,⟨⟨(R u76 Z182 76),(R u39 Z1993 39),Z3684,(R (R Z7009 u44 44) u108 108)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R u45 (R u39 Z2396 39) 45),(R Z4800 u72 72),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u88 Z1133 88),Z2780,(R (R Z5298 u79 79) u112 112),(R u88 Z1133 88)⟩,⟨(R u29 Z1509 29),(R (R Z3099 u108 108) u128 128),Z5530,(R u29 Z1509 29)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1762,(R (R Z3263 u95 95) u125 125),(R Z5644 u112 112)⟩,⟨Z308,(R Z2184 u108 108),Z3878,(R (R Z7494 u44 44) u108 108)⟩,⟨Z928,(R u49 Z2525 49),(R Z4847 u72 72),Z928⟩,⟨(R u93 Z1281 93),Z2976,(R (R Z5399 u56 56) u120 120),(R u93 Z1281 93)⟩⟩,⟨⟨(R u65 Z64 65),Z1837,Z3451,(R (R (R Z5853 u56 56) u112 112) u120 120)⟩,⟨(R Z455 u77 77),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z4352 u112 112),(R (R Z7616 u44 44) u108 108)⟩,⟨(R u28 Z991 28),(R u113 Z2604 113),(R Z5196 u79 79),(R u28 Z991 28)⟩,⟨(R (R Z1356 u92 92) u94 94),Z2996,Z5442,(R (R Z1356 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z125 65),Z1943,Z3531,(R (R Z6805 u64 64) u128 128)⟩,⟨(R Z536 u12 12),(R u45 (R u14 Z2338 14) 45),(R (R (R (R Z4780 u56 56) u72 72) u79 79) u120 120),(R (R Z7807 u64 64) u128 128)⟩,⟨(R u93 Z1077 93),(R Z2679 u120 120),(R Z5229 u79 79),(R u93 Z1077 93)⟩,⟨(R u28 Z1428 28),Z3038,Z5498,(R u28 Z1428 28)⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z2032 39),Z3759,(R (R Z7046 u44 44) u108 108)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z2456 u44 44) u64 64),(R (R (R Z4809 u56 56) u72 72) u120 120),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1146 u94 94),(R u39 Z2807 39),(R (R Z5304 u79 79) u112 112),(R Z1146 u94 94)⟩,⟨(R u29 Z1566 29),Z3158,Z5558,(R u29 Z1566 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1814 u103 103),Z3328,(R (R (R Z5698 u56 56) u112 112) u120 120)⟩,⟨(R u39 Z320 39),(R Z2188 u108 108),Z3882,Z7535⟩,⟨Z941,(R u113 Z2550 113),(R Z4873 u72 72),Z941⟩,⟨Z1304,Z2984,(R (R Z5412 u56 56) u120 120),Z1304⟩⟩,⟨⟨(R u65 Z71 65),Z1851,Z3456,(R (R Z5858 u56 56) u120 120)⟩,⟨(R u14 Z476 14),(R u109 Z2318 109),(R (R Z4408 u56 56) u120 120),(R (R Z7741 u44 44) u108 108)⟩,⟨(R u28 Z1003 28),(R u113 Z2614 113),(R Z5208 u79 79),(R u28 Z1003 28)⟩,⟨(R u28 Z1368 28),Z3006,(R Z5449 u112 112),(R u28 Z1368 28)⟩⟩,⟨⟨Z139,Z1971,Z3589,(R (R Z6849 u44 44) u108 108)⟩,⟨(R u76 Z547 76),(R u109 Z2363 109),(R Z4787 u72 72),(R u76 Z547 76)⟩,⟨Z1105,(R Z2731 u125 125),(R Z5234 u79 79),Z1105⟩,⟨(R u29 Z1477 29),Z3044,(R (R Z5504 u56 56) u120 120),(R u29 Z1477 29)⟩⟩,⟨⟨(R u14 Z255 14),(R u39 Z2039 39),Z3764,(R (R Z7100 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z4814 u72 72),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1175 88),(R (R Z2836 u103 103) u120 120),(R (R (R Z5309 u56 56) u79 79) u120 120),(R u88 Z1175 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z3205 u125 125) u128 128),Z5574,(R u49 (R u1 Z1669 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1821,Z3341,(R (R Z5785 u56 56) u120 120)⟩,⟨Z354,Z2235,(R (R (R Z4033 u56 56) u72 72) u120 120),(R (R Z7556 u64 64) u128 128)⟩,⟨Z980,(R u113 Z2555 113),(R Z4887 u72 72),Z980⟩,⟨(R u28 Z1323 28),Z2988,Z5425,(R u28 Z1323 28)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1865 u108 108),Z3464,(R (R (R Z5865 u56 56) u112 112) u120 120)⟩,⟨(R u76 Z499 76),Z2329,(R (R (R Z4695 u56 56) u112 112) u120 120),(R (R Z7758 u64 64) u128 128)⟩,⟨(R u88 Z1021 88),(R Z2651 u56 56),(R Z5215 u79 79),(R u88 Z1021 88)⟩,⟨Z1406,Z3029,Z5471,Z1406⟩⟩,⟨⟨(R Z165 u12 12),Z1975,Z3620,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128)⟩,⟨(R u80 (R u76 Z596 76) 80),(R u45 Z2385 45),(R (R (R Z4795 u56 56) u72 72) u120 120),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1119 u24 24),Z2769,(R (R (R Z5254 u56 56) u79 79) u120 120),(R Z1119 u24 24)⟩,⟨(R u29 Z1505 29),(R u28 Z3056 28),(R (R Z5517 u56 56) u120 120),(R u29 Z1505 29)⟩⟩,⟨⟨(R u14 Z264 14),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z3823,(R (R Z7145 u44 44) u108 108)⟩,⟨Z883,(R u113 Z2508 113),(R (R (R Z4822 u56 56) u72 72) u120 120),Z883⟩,⟨(R u88 Z1181 88),(R u113 Z2928 113),Z5324,(R u88 Z1181 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z3209 u94 94) u125 125),(R Z5578 u112 112),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1749,(R (R (R Z3259 u95 95) u125 125) u128 128),Z5586⟩,⟨(R Z298 u78 78),(R u109 Z2122 109),Z3873,(R (R Z7363 u44 44) u108 108)⟩,⟨Z923,(R u113 Z2515 113),(R Z4842 u72 72),Z923⟩,⟨(R u96 (R u88 Z1238 88) 96),Z2965,(R (R Z5359 u56 56) u120 120),(R u96 (R u88 Z1238 88) 96)⟩⟩,⟨⟨(R u1 Z43 1),Z1830,Z3412,(R Z5808 u112 112)⟩,⟨(R (R Z378 u16 16) u24 24),(R Z2240 u108 108),Z4336,(R (R Z7611 u64 64) u128 128)⟩,⟨Z986,(R u49 Z2579 49),(R (R (R Z4900 u56 56) u72 72) u120 120),Z986⟩,⟨Z1353,Z2993,Z5437,Z1353⟩⟩,⟨⟨(R u65 Z115 65),(R u109 Z1906 109),Z3498,Z6740⟩,⟨Z529,(R u45 Z2335 45),(R (R Z4772 u72 72) u79 79),(R (R Z7797 u44 44) u108 108)⟩,⟨(R u88 Z1034 88),(R Z2675 u120 120),(R Z5220 u79 79),(R u88 Z1034 88)⟩,⟨(R u28 Z1415 28),Z3034,(R Z5489 u112 112),(R u28 Z1415 28)⟩⟩,⟨⟨(R Z190 u72 72),(R u39 Z1996 39),Z3735,(R (R Z7015 u64 64) u128 128)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R u45 (R u39 Z2397 39) 45),(R Z4801 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u88 Z1134 88),(R Z2782 u120 120),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u88 Z1134 88)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R (R Z3101 u92 92) u108 108) u128 128),Z5531,(R u29 (R u14 Z1510 14) 29)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1799,Z3317,(R Z5645 u112 112)⟩,⟨(R u39 Z309 39),(R Z2185 u108 108),Z3879,(R (R Z7500 u64 64) u128 128)⟩,⟨Z932,(R u49 Z2526 49),(R (R (R Z4864 u56 56) u72 72) u120 120),Z932⟩,⟨(R u93 Z1286 93),Z2978,(R (R Z5404 u56 56) u120 120),(R u93 Z1286 93)⟩⟩,⟨⟨(R u65 Z66 65),Z1845,Z3452,(R Z5854 u112 112)⟩,⟨Z459,(R u109 Z2313 109),(R (R Z4356 u56 56) u120 120),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z992,(R u113 Z2605 113),(R (R Z5203 u79 79) u112 112),Z992⟩,⟨(R Z1358 u94 94),Z2998,Z5444,(R Z1358 u94 94)⟩⟩,⟨⟨(R u65 Z126 65),Z1956,Z3536,(R (R Z6817 u64 64) u128 128)⟩,⟨(R u76 Z541 76),(R u45 (R u14 Z2339 14) 45),(R (R Z4781 u72 72) u79 79),(R (R Z7811 u64 64) u128 128)⟩,⟨(R u93 Z1082 93),(R Z2680 u120 120),(R (R Z5230 u79 79) u112 112),(R u93 Z1082 93)⟩,⟨(R u29 Z1468 29),Z3041,(R (R (R Z5499 u56 56) u112 112) u120 120),(R u29 Z1468 29)⟩⟩,⟨⟨(R Z244 u77 77),(R u39 Z2034 39),Z3761,(R (R Z7088 u44 44) u108 108)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z2457 u16 16) u44 44),(R Z4810 u72 72),(R (R Z748 u13 13) u16 16)⟩,⟨Z1164,Z2828,(R (R Z5306 u79 79) u112 112),Z1164⟩,⟨(R u29 Z1567 29),(R (R Z3181 u61 61) u64 64),(R (R Z5568 u56 56) u120 120),(R u29 Z1567 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1817 u103 103),Z3331,(R Z5700 u112 112)⟩,⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z2189,Z3884,(R (R Z7539 u44 44) u108 108)⟩,⟨Z960,(R u113 Z2551 113),(R Z4874 u72 72),Z960⟩,⟨Z1307,Z2985,(R (R Z5414 u56 56) u120 120),Z1307⟩⟩,⟨⟨Z88,Z1854,Z3458,(R (R Z5859 u56 56) u120 120)⟩,⟨(R u14 Z478 14),(R u109 Z2319 109),(R (R Z4576 u56 56) u120 120),(R (R Z7747 u64 64) u128 128)⟩,⟨(R u28 Z1004 28),(R u113 Z2615 113),(R Z5209 u79 79),(R u28 Z1004 28)⟩,⟨(R u28 Z1370 28),Z3018,(R (R Z5450 u56 56) u120 120),(R u28 Z1370 28)⟩⟩,⟨⟨Z141,Z1972,Z3591,(R (R Z6856 u44 44) u108 108)⟩,⟨(R u76 Z548 76),Z2382,(R Z4789 u72 72),(R u76 Z548 76)⟩,⟨Z1114,Z2734,(R (R Z5242 u79 79) u112 112),Z1114⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z3045,Z5507,(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩⟩,⟨⟨(R u14 Z261 14),Z2045,Z3793,(R (R Z7106 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z4817 u72 72),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1177 88),(R (R Z2837 u103 103) u120 120),Z5317,(R u88 Z1177 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z3206 u94 94) u125 125) u128 128),Z5575,(R u49 (R u1 Z1678 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1822,Z3359,(R Z5797 u112 112)⟩,⟨Z360,(R Z2236 u108 108),(R (R (R Z4036 u56 56) u72 72) u120 120),(R (R Z7590 u44 44) u108 108)⟩,⟨Z981,(R u113 Z2556 113),(R (R (R Z4890 u56 56) u72 72) u120 120),Z981⟩,⟨Z1332,Z2989,(R (R Z5427 u56 56) u120 120),Z1332⟩⟩,⟨⟨(R u1 Z92 1),(R Z1866 u108 108),Z3465,(R Z5866 u112 112)⟩,⟨(R u76 Z501 76),(R u45 Z2330 45),(R (R (R Z4696 u56 56) u112 112) u120 120),(R (R Z7769 u44 44) u108 108)⟩,⟨(R u88 Z1022 88),Z2652,(R Z5216 u79 79),(R u88 Z1022 88)⟩,⟨(R (R Z1407 u92 92) u95 95),Z3030,Z5472,(R (R Z1407 u92 92) u95 95)⟩⟩,⟨⟨(R Z166 u12 12),Z1976,Z3633,(R (R Z6873 u64 64) u128 128)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u45 Z2386 45),(R Z4796 u72 72),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1121 u24 24),Z2770,(R (R (R Z5281 u56 56) u79 79) u120 120),(R Z1121 u24 24)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R u28 Z3061 28),Z5525,(R u29 (R u14 Z1506 14) 29)⟩⟩,⟨⟨(R u14 Z267 14),(R u45 Z2084 45),Z3830,(R (R Z7151 u64 64) u128 128)⟩,⟨Z894,(R u113 Z2509 113),(R Z4824 u72 72),Z894⟩,⟨(R u88 Z1184 88),(R Z2942 u125 125),Z5325,(R u88 Z1184 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3211,(R (R Z5581 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1751,(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z5638 u112 112)⟩,⟨(R (R Z299 u72 72) u78 78),Z2136,Z3874,(R (R Z7376 u64 64) u128 128)⟩,⟨Z926,(R u113 Z2516 113),(R (R (R Z4845 u56 56) u72 72) u120 120),Z926⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z2973,Z5360,(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩⟩,⟨⟨(R u1 Z45 1),Z1831,Z3417,(R (R (R Z5843 u56 56) u112 112) u120 120)⟩,⟨(R (R Z379 u16 16) u24 24),(R u45 Z2297 45),Z4345,(R (R Z7612 u44 44) u108 108)⟩,⟨Z988,(R u113 Z2602 113),(R Z5193 u79 79),Z988⟩,⟨(R (R Z1354 u92 92) u94 94),Z2994,(R (R Z5439 u56 56) u120 120),(R (R Z1354 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z117 65),Z1924,Z3527,Z6742⟩,⟨Z530,(R u45 (R u14 Z2336 14) 45),(R (R Z4775 u72 72) u79 79),(R (R Z7800 u44 44) u108 108)⟩,⟨(R u29 Z1044 29),(R Z2676 u120 120),(R Z5221 u79 79),(R u29 Z1044 29)⟩,⟨(R u28 Z1417 28),Z3035,(R (R Z5490 u56 56) u120 120),(R u28 Z1417 28)⟩⟩,⟨⟨(R u1 Z195 1),(R u39 Z2001 39),Z3756,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128)⟩,⟨(R (R Z745 u13 13) u16 16),(R u45 Z2398 45),(R Z4803 u72 72),(R (R Z745 u13 13) u16 16)⟩,⟨(R u88 Z1137 88),(R Z2783 u120 120),(R Z5302 u79 79),(R u88 Z1137 88)⟩,⟨(R u29 Z1564 29),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z5547 u56 56) u120 120),(R u29 Z1564 29)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1811,Z3323,(R Z5646 u112 112)⟩,⟨(R u39 Z310 39),(R Z2186 u108 108),Z3880,(R (R Z7524 u44 44) u108 108)⟩,⟨Z933,(R u49 Z2532 49),(R Z4869 u72 72),Z933⟩,⟨(R u93 Z1287 93),Z2979,(R (R (R Z5408 u56 56) u112 112) u120 120),(R u93 Z1287 93)⟩⟩,⟨⟨(R u65 Z67 65),Z1848,Z3454,(R Z5856 u112 112)⟩,⟨(R u14 Z465 14),(R u109 Z2314 109),Z4365,(R (R Z7622 u64 64) u128 128)⟩,⟨(R u28 Z997 28),(R u113 Z2612 113),(R (R (R Z5204 u56 56) u79 79) u120 120),(R u28 Z997 28)⟩,⟨(R (R Z1359 u92 92) u94 94),Z2999,Z5447,(R (R Z1359 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z128 65),Z1966,Z3538,(R (R Z6841 u44 44) u108 108)⟩,⟨(R u76 Z542 76),(R u109 Z2360 109),(R (R Z4782 u72 72) u79 79),(R (R Z7814 u64 64) u128 128)⟩,⟨(R u93 Z1083 93),(R u113 Z2708 113),(R (R (R Z5231 u56 56) u79 79) u120 120),(R u93 Z1083 93)⟩,⟨(R u29 Z1470 29),Z3042,(R Z5500 u112 112),(R u29 Z1470 29)⟩⟩,⟨⟨Z247,(R u39 Z2035 39),Z3762,Z7089⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z4811 u72 72),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1169 u24 24),Z2831,(R (R (R Z5307 u56 56) u79 79) u120 120),(R Z1169 u24 24)⟩,⟨(R u29 Z1568 29),(R (R Z3182 u61 61) u64 64),(R Z5572 u112 112),(R u29 Z1568 29)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1818,Z3335,(R Z5701 u112 112)⟩,⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z2230,Z3885,(R (R Z7546 u44 44) u108 108)⟩,⟨Z970,(R u113 Z2552 113),(R Z4875 u72 72),Z970⟩,⟨Z1315,Z2986,Z5419,Z1315⟩⟩,⟨⟨(R u1 Z89 1),Z1856,Z3460,(R (R (R Z5863 u56 56) u112 112) u120 120)⟩,⟨(R Z483 u12 12),(R u109 Z2322 109),(R (R Z4608 u56 56) u120 120),(R (R Z7748 u44 44) u108 108)⟩,⟨(R u28 Z1009 28),(R u113 Z2616 113),(R Z5212 u79 79),(R u28 Z1009 28)⟩,⟨Z1374,Z3026,Z5451,Z1374⟩⟩,⟨⟨Z147,Z1973,Z3596,(R (R Z6862 u64 64) u128 128)⟩,⟨(R Z564 u79 79),(R u45 Z2383 45),(R Z4790 u72 72),(R Z564 u79 79)⟩,⟨(R Z1116 u24 24),Z2754,(R (R (R Z5243 u56 56) u79 79) u120 120),(R Z1116 u24 24)⟩,⟨(R u93 Z1493 93),Z3046,Z5508,(R u93 Z1493 93)⟩⟩,⟨⟨(R u14 Z262 14),Z2048,Z3794,(R (R Z7130 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2506 113),(R Z4819 u72 72),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1178 88),(R (R Z2838 u103 103) u120 120),Z5320,(R u88 Z1178 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z3207 u94 94) u125 125) u128 128),Z5576,(R u49 (R u1 Z1679 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1824,Z3392,(R (R Z5798 u56 56) u120 120)⟩,⟨Z366,(R Z2237 u108 108),(R Z4041 u72 72),(R (R Z7598 u44 44) u108 108)⟩,⟨Z983,(R u113 Z2557 113),(R (R (R (R Z4894 u56 56) u72 72) u112 112) u120 120),Z983⟩,⟨Z1341,Z2990,Z5429,Z1341⟩⟩,⟨⟨(R u1 Z99 1),(R Z1868 u108 108),Z3488,(R Z5867 u112 112)⟩,⟨(R Z510 u78 78),(R u45 Z2331 45),(R (R Z4768 u72 72) u79 79),(R (R Z7775 u64 64) u128 128)⟩,⟨Z1025,Z2662,(R (R Z5217 u79 79) u112 112),Z1025⟩,⟨(R (R Z1408 u92 92) u95 95),Z3031,(R Z5476 u112 112),(R (R Z1408 u92 92) u95 95)⟩⟩,⟨⟨(R Z167 u12 12),(R u39 Z1984 39),Z3639,(R (R Z6900 u64 64) u128 128)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u45 Z2394 45),(R Z4797 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u88 Z1122 88),Z2777,(R (R Z5293 u79 79) u112 112),(R u88 Z1122 88)⟩,⟨(R u29 Z1507 29),(R u28 Z3067 28),(R (R Z5528 u56 56) u120 120),(R u29 Z1507 29)⟩⟩,⟨⟨Z283,(R u109 Z2110 109),Z3861,(R (R Z7162 u64 64) u128 128)⟩,⟨Z906,(R u113 Z2511 113),(R Z4825 u72 72),Z906⟩,⟨(R Z1200 u95 95),Z2946,Z5328,(R Z1200 u95 95)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z3234 u61 61) u64 64),(R (R Z5582 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12065 ok12065)
