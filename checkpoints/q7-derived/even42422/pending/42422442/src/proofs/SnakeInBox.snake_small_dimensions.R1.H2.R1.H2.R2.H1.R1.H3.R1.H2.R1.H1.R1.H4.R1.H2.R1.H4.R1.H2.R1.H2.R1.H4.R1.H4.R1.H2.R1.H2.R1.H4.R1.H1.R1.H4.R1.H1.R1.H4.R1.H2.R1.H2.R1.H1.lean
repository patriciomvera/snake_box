import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 118759604486200) (lf 90117)) (node (lf 8486322024707295297670) (lf 900818886352863248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 1098963530357309448) (lf 17114325175) (lf 17114325175)) (node (lf 860201) (lf 1153012773199069192) (lf 860201) (lf 860201))) (node (node (lf 4899086345) (lf 138551552344080) (lf 1108016358136594512) (lf 4899086345)) (node (lf 1062952877763625100) (lf 9298059818845317169180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147973) (lf 1130538756333289492) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577896691) (lf 972878683977482252) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957263) (lf 819749701120606252) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025331) (lf 7896071247040891846696) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564352197) (lf 138001057972280) (lf 14564352197) (lf 14564352197)) (node (lf 14020088513050138345532) (lf 1153012774004375572) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478020865789331144716) (lf 963882481382768716) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495992488) (lf 7896107282434980642868) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2105561) (lf 135254427000950) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 9076870023447705403414) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3375481) (lf 1153030369411907652) (lf 1597579)) (node (lf 57728185999397) (lf 918844280247222288) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 882790748511567884) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 972886380290555912) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 900805692213190684) (lf 1153051262549065832) (lf 11476787339)) (node (lf 1071961176664260774) (lf 7895981169550786134046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1679563) (lf 1062934734277804054) (lf 1679563) (lf 1679563)) (node (lf 16980549861) (lf 1098997065730392076) (lf 16980549861) (lf 16980549861))) (node (node (lf 3557007381) (lf 900815587818102830) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 9297969755648862617644) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 118760410406980) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061709118619838) (lf 140751985082388) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12819095695) (lf 810733698323546128) (lf 12819095695) (lf 12819095695)) (node (lf 1564843) (lf 7896125297933001785398) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 1130537662727225452) (lf 1925315) (lf 1925315)) (node (lf 3506485) (lf 1153022670682914852) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 1153051260133146692) (lf 11074084997)) (node (lf 828755251310133384) (lf 7895918118056491204636) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758931077) (lf 738675560569667598) (lf 13758931077) (lf 13758931077)) (node (lf 130307497500845) (lf 8707908112678497615880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049483) (lf 810734798842003486) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020234769) (lf 9371765731446508404766) (lf 3020234769) (lf 3020234769)) (node (lf 100344827939107644646129676) (lf 1044925283906158628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140204310421687) (lf 8560027918612425900046) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5838921751) (lf 864791194952532022) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 9372080991117006307372) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 138003206422598) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608610) (lf 963857187447488528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 9298077857433082495048) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 1152998479547695112) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 1153049058962374692) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 98966985670672) (lf 1153055658313941062) (lf 4764852231)) (node (lf 3020201997) (lf 9371720694350722990108) (lf 3020201997) (lf 3020201997)) (node (lf 1646665) (lf 747682760227078164) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 8707529812508821061644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961376916589078724614) (lf 783718705078321192) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 7084324435803647606824) (lf 16308936883) (lf 16308936883)) (node (lf 15973564558) (lf 118758397141030) (lf 15973564558) (lf 15973564558)) (node (lf 1693418338862825528) (lf 1153030365788028942) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7896026205551422750854) (lf 1135012670153392192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 9298059828740921819182) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 138004279394384) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 972886381230080022) (lf 3375385) (lf 3375385))) (node (node (lf 1368103) (lf 864785690750451728) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 828747552714588168) (lf 4362592311) (lf 4362592311)) (node (lf 6912794663) (lf 972859992011096072) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 1044953871946678310) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1062968271664152632) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1144013269854748688) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 140747891343368) (lf 1581121) (lf 1581121)) (node (lf 128108541542600) (lf 972878683709046792) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 110512261111941) (lf 711654507528044572) (lf 1062977069904658536) (lf 110512261111941)) (node (lf 7449468967) (lf 9371909845535072895004) (lf 7449468967) (lf 7449468967)) (node (lf 128106595147913) (lf 747682760361295894) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 8707745985290935238668) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957257) (lf 918828892922937388) (lf 5435957257) (lf 5435957257)) (node (lf 103916265447573) (lf 9298059825442386935848) (lf 103916265447573) (lf 103916265447573)) (node (lf 14161584277) (lf 1130531062167699512) (lf 14161584277) (lf 14161584277)) (node (lf 1153060609606975724) (lf 882786896194338836) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537312397) (lf 1144026463994478659) (lf 10537312397) (lf 10537312397)) (node (lf 516157) (lf 9371864822732938641460) (lf 516157) (lf 516157)) (node (lf 843811) (lf 1130533264412213352) (lf 843811) (lf 843811)) (node (lf 3309861) (lf 6789149506826970382372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3473785) (lf 1071964470836330564) (lf 872488965)) (node (lf 7046766601) (lf 963882476215304208) (lf 7046766601) (lf 7046766601)) (node (lf 1613893) (lf 137998105182220) (lf 1613893) (lf 1613893)) (node (lf 7315742797) (lf 118756383260680) (lf 7315742797) (lf 7315742797))) (node (node (lf 15944059559947) (lf 963856087936163868) (lf 9076870070726705397868) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 7379481342685233922078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 1107970730551590934) (lf 1663115) (lf 1663115)) (node (lf 1135041812513980596) (lf 6051198666989325418510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12147925139) (lf 918841538044854318) (lf 12147925139) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 7379562415175108132908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617996332616565440534) (lf 1062957274601717828) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249067201) (lf 1153055654958497812) (lf 17249067201) (lf 17249067201))) (node (node (lf 1581215) (lf 918820090991050768) (lf 1581215) (lf 1581215)) (node (lf 1466523) (lf 9372080996614564446262) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 1108016360619688046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 1153029267752779812) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 1071965570347958342) (lf 13221601413)) (node (lf 1044936279962452104) (lf 7084306414808068325404) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027664485213765386246) (lf 891797947900542990) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1067481769849749676) (lf 1153051256106614792) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479093893) (lf 900806791725080606) (lf 112710479093893) (lf 112710479093893)) (node (lf 368657) (lf 9298023791147809767454) (lf 368657) (lf 368657)) (node (lf 130305886822541) (lf 1130533259848810532) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310192311) (lf 9076536752677232869390) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488019) (lf 963870381587324982) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 9297969756748374245422) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270018969750) (lf 1130533262130511942) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211529) (lf 828744800177422358) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 783718697226534928) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107741) (lf 9372081006510169096264) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 8707502788712033533960) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 8560118003799113007142) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 105557411520528) (lf 130856380121168) (lf 9597689991)) (node (lf 95119232770189) (lf 9371729701549977747484) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 1130511268542185492) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976937) (lf 6125057699778824273932) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671480971) (lf 900827139132686376) (lf 10671480971) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 7379481348182792060968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 1062940781927301158) (lf 44535388905489) (lf 44535388905489)) (node (lf 1024123) (lf 1062968268845580302) (lf 1024123) (lf 1024123))) (node (node (lf 3825377289) (lf 918844280247222307) (lf 3825377289) (lf 3825377289)) (node (lf 466999) (lf 9371864819434403758126) (lf 466999) (lf 466999)) (node (lf 1728715) (lf 138004682096720) (lf 1728715) (lf 1728715)) (node (lf 3522841) (lf 1044917583902015510) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120682653817520134) (lf 1135001672419213328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 891797947497889800) (lf 4228309039) (lf 4228309039)) (node (lf 15638257831) (lf 6125057697579801018376) (lf 15638257831) (lf 15638257831)) (node (lf 3539277) (lf 8707908129171172032550) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 140751985377336) (lf 1335429)) (node (lf 7046766631) (lf 963870381587218448) (lf 7046766631) (lf 7046766631)) (node (lf 141300197728441) (lf 1130484879725854732) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108541313192) (lf 7305793433487435923464) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 900812293645844612) (lf 878296495806578716) (lf 140753059381352) (lf 900812293645844612)) (node (lf 61026049777679) (lf 7084306415907579953182) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 1130511268676403222) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389566579) (lf 118756651696140) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 9371864816135868874792) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443449493) (lf 1130534360702631992) (lf 16443449493) (lf 16443449493)) (node (lf 2089087) (lf 891794095449096212) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1144031961552699459) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 7379562420672666271798) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 1130537662458789992) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1044953873959944260) (lf 1409392645)) (node (lf 128104447402149) (lf 1144031961552699408) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940559313576148996) (lf 1062934733606715404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389500973) (lf 1098953083654373384) (lf 8389500973) (lf 8389500973))) (node (node (lf 24740957921293) (lf 1144021518205829148) (lf 24740957921293) (lf 24740957921293)) (node (lf 385069) (lf 7379508364282998194206) (lf 385069) (lf 385069)) (node (lf 59928820162629) (lf 747687708499165220) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986896951) (lf 6051207674188580175886) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147925125) (lf 1144009973803499566) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407757334) (lf 7527172396562072010796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 1130537660042870852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 7231862349700968775702) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 756691601501437968) (lf 319523) (lf 319523)) (node (lf 2056347) (lf 9371846814931498893376) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 140754334679156) (lf 7047258149) (lf 7047258149)) (node (lf 3522875) (lf 1153030367264423972) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 86865915133968) (lf 1044953874094161990) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 9371702679952213475356) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 1044920335231418382) (lf 14430052551) (lf 14430052551)) (node (lf 1957999) (lf 639588118269378572) (lf 1957999) (lf 1957999))) (node (node (lf 918820095354028164) (lf 963857187447791646) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 532497) (lf 9298059819944828796958) (lf 532497) (lf 532497)) (node (lf 1062962225558880396) (lf 828753601303609382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1144050111280234678) (lf 7305739393590442262542) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118208171532423) (lf 1144014371850010678) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 9371765740242601426990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 1130537660177088582) (lf 14564384969) (lf 14564384969)) (node (lf 3244301) (lf 1153022669743390742) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 900812289282998288) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980123837) (lf 698134917183275016) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 666607517010395144) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 1153029267886997542) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134610055) (lf 109964249595920) (lf 1062977062656868432) (lf 10134610055)) (node (lf 130304812884133) (lf 7896026204447548293148) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 137998642053140) (lf 44535120437257) (lf 44535120437257)) (node (lf 909417) (lf 972867688861040652) (lf 909417) (lf 909417))) (node (node (lf 11745222791) (lf 963877533915988008) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 7527082322370501181480) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1107976778201088038) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 9076861011850404134926) (lf 2072827) (lf 2072827))) (node (node (lf 237595) (lf 963880277192015939) (lf 237595) (lf 237595)) (node (lf 466997) (lf 7084369478396991160372) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 17181139024) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 1044953870872936470) (lf 3473693) (lf 3473693))) (node (node (lf 127005338443943) (lf 864786790262095888) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341871) (lf 118757658787848) (lf 8523341871) (lf 8523341871)) (node (lf 16577781959) (lf 8707601867903835865096) (lf 16577781959) (lf 16577781959)) (node (lf 3359063) (lf 7305793459875714990136) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 891820483728162884) (lf 1335431)) (node (lf 3825541157) (lf 918839882200645648) (lf 3825541157) (lf 3825541157)) (node (lf 565315) (lf 747682759690207244) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 810737553593761820) (lf 140753998905462) (lf 2885787659)) (node (lf 131404458746023) (lf 6715389548831227346974) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044953874296258696) (lf 137998776270870) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13724936101522781798452) (lf 140746884251660) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161436819) (lf 819750800632234030) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134154915823764) (lf 891820488761327684) (lf 134154915823764) (lf 134154915823764)) (node (lf 14093884496544365527102) (lf 1044916484390387732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 711654505045000208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 7527172402059630149686) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 140754334580840) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 7305739405685070168100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 140751985475652) (lf 4630683653)) (node (lf 101716168319113) (lf 6715326497336932417564) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713432342661) (lf 1130537656284774412) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127639725) (lf 1062968268442927112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 774706001822973982) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461201) (lf 7379517371482252951582) (lf 4362461201) (lf 4362461201)) (node (lf 100344827939109294114947140) (lf 891802896575283236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986667575) (lf 6789140487533087719438) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 963869287243235380) (lf 5838659603) (lf 5838659603)) (node (lf 135802505339063) (lf 7896125292435443646508) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 140754334285892) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326211) (lf 8781388851895389683734) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 819741997224149008) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 9298122889031309770816) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 630578719991365640) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 1062968270321975332) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 107213926793232) (lf 140751985492038) (lf 2617319431)) (node (lf 15772016811) (lf 7084324429206577840156) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 1130534357884059662) (lf 15503909063) (lf 15503909063)) (node (lf 17114718443) (lf 6789068428839538032652) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828892453707908) (lf 1144003926154002462) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7717953587) (lf 9298122870339612098590) (lf 7717953587) (lf 7717953587)) (node (lf 16040681615) (lf 891803996086911014) (lf 16040681615) (lf 16040681615)) (node (lf 7986913385) (lf 9076680867865308987406) (lf 7986913385) (lf 7986913385))) (node (node (lf 963857191810515078) (lf 900827140743299136) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 140754334302278) (lf 761931) (lf 761931)) (node (lf 3244303) (lf 8560172038198548529174) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855906) (lf 1144006672784883728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12684992669) (lf 738675560167014408) (lf 12684992669) (lf 12684992669)) (node (lf 7449927751) (lf 6789077433839769534472) (lf 7449927751) (lf 7449927751)) (node (lf 3424585) (lf 118758396526630) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355901063) (lf 117658683621392) (lf 1071986461069115472) (lf 13355901063)) (node (lf 1062952877763674276) (lf 7896071240443822080028) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12101424440460528091144) (lf 1062934734143586324) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 893009) (lf 1153011673955860492) (lf 893009) (lf 893009))) (node (node (lf 1140973581) (lf 783720904101576748) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 9297978760649094119464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 1130511270958104632) (lf 1728659) (lf 1728659)) (node (lf 2072701) (lf 1153003977911222292) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 1135017070347386952) (lf 1269907) (lf 1269907)) (node (lf 106115288719541) (lf 7527136372163099492404) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 129756868862060) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 140751985098774) (lf 3408159) (lf 3408159))) (node (node (lf 127005875364007) (lf 1135002771930857488) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 1062934733338279944) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 747672310303211528) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 1153029269094957112) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 1044936275599687736) (lf 90119)) (node (lf 1384489) (lf 918833285130780688) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 1130537656016338952) (lf 12819226783) (lf 12819226783)) (node (lf 7047028777) (lf 7231952413996934955016) (lf 7047028777) (lf 7047028777))) (node (node (lf 4899282953) (lf 139648916504592) (lf 140753461166160) (lf 4899282953)) (node (lf 1433647) (lf 9371846795140289593372) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 140747891441684) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662547) (lf 8707691942095406694412) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 819749694678155308) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 9298023796645367906344) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449555) (lf 118759605100600) (lf 16443449555) (lf 16443449555)) (node (lf 114852565098911132447113276) (lf 828743700665794580) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164980977407000588) (lf 963882476215304259) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565532897460) (lf 9298059832039456702516) (lf 105565532897460) (lf 105565532897460)) (node (lf 2097368) (lf 138005219836022) (lf 2097368) (lf 2097368)) (node (lf 3195173) (lf 1153052356557783062) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3408249) (lf 118760409792580) (lf 1335443)) (node (lf 57727112224777) (lf 963880277192015888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 891797947766325260) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 8560181037701221892104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 900805692213452828) (lf 1153052362060709992) (lf 13624270987)) (node (lf 1071952929991475342) (lf 9297933719155262193694) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772262603) (lf 1071941933532561430) (lf 15772262603) (lf 15772262603)) (node (lf 139104664461493) (lf 1108004264985149452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836931262867980292) (lf 900827139535339566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424767508519) (lf 7379517379178834346028) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907527) (lf 138003206406212) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153061709118554302) (lf 8707908119275567382548) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 855771350710796430) (lf 819740897712504848) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 9371864823832450269238) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 1108015261108060268) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 7305793448880598712356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 118760544010310) (lf 13221568645)) (node (lf 1044936279962468516) (lf 9371657643955939688476) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412634141899923931268) (lf 747682759824424974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127393965) (lf 9076842994153359736840) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093899) (lf 819744752982736926) (lf 112710479093899) (lf 112710479093899)) (node (lf 368681) (lf 7379562407478526738462) (lf 368681) (lf 368681)) (node (lf 100344827939109294114897932) (lf 1044925281758674980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805995245751) (lf 8707601871202370748430) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650327059) (lf 864791188510081078) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418983) (lf 7084360467899201519662) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068102) (lf 1044943975603830854) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3547567) (lf 972868789043773462) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 1134993975837704208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107765) (lf 9371864833728054919240) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 6789041405042750504968) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 9076861023945032040484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 98960543219728) (lf 1153056757825585222) (lf 2617434119)) (node (lf 7315234853) (lf 7084333436405832597532) (lf 7315234853) (lf 7315234853)) (node (lf 44535120453701) (lf 828747553519894548) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 972859992279531532) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448974183116652550) (lf 810740302842593320) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 7527046293573482151976) (lf 12282388627) (lf 12282388627)) (node (lf 15973531790) (lf 138003206160422) (lf 15973531790) (lf 15973531790)) (node (lf 206716105818168) (lf 118756785913870) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1543675913) (lf 1135012667535679552) (lf 1543675913) (lf 1543675913)) (node (lf 4362543159) (lf 9371846805035894243374) (lf 4362543159) (lf 4362543159)) (node (lf 1007691) (lf 129752774836304) (lf 1007691) (lf 1007691)) (node (lf 3408153) (lf 8560181045397803286550) (lf 3408153) (lf 3408153))) (node (node (lf 30239724216359) (lf 900814488306286608) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592303) (lf 1130504670667014152) (lf 4362592303) (lf 4362592303)) (node (lf 16040927463) (lf 8559964864919107715080) (lf 16040927463) (lf 16040927463)) (node (lf 3440973) (lf 1071975469710950438) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1071975470918910008) (lf 1106053)) (node (lf 57727112241189) (lf 864791188308672528) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 140754333794312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 128108541542568) (lf 8560117987306438590472) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 92368171745412) (lf 878288799225069596) (lf 1071984269159415912) (lf 92368171745412)) (node (lf 4228243471) (lf 6346436652957855711262) (lf 4228243471) (lf 4228243471)) (node (lf 128107668906181) (lf 1130494776001740822) (lf 128107668906181) (lf 128107668906181)) (node (lf 16309182643) (lf 891789697402585100) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 918841537910636588) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 9371846801737359360040) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443400341) (lf 1062950677531951160) (lf 16443400341) (lf 16443400341)) (node (lf 1153060609606975676) (lf 972885281584218132) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684861589) (lf 1144026468625399884) (lf 12684861589) (lf 12684861589)) (node (lf 499763) (lf 9298122882434240004148) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 1071984265065775208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 7231871364596804927524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1098986069003206724) (lf 1409359877)) (node (lf 57728185999369) (lf 1135019264605519888) (lf 57728185999369) (lf 57728185999369)) (node (lf 42336097181701) (lf 118757658820620) (lf 42336097181701) (lf 42336097181701)) (node (lf 68726792478765) (lf 1044909887320621064) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957888523) (lf 1134992876326379548) (lf 1153052362329145452) (lf 24740957888523)) (node (lf 3154485289) (lf 7895990176750040891422) (lf 3154485289) (lf 3154485289)) (node (lf 15772246155) (lf 1130538756467507222) (lf 15772246155) (lf 15772246155)) (node (lf 2023543) (lf 666610815545278478) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 963865983540813870) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 7527136367765052981292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 1130533261996294212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050817) (lf 1153056754470141972) (lf 17249050817) (lf 17249050817))) (node (node (lf 1581213) (lf 963856087935844368) (lf 1581213) (lf 1581213)) (node (lf 2056371) (lf 7527172407557188288576) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1130538762373087342) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 972886382169604132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 89620666875920) (lf 1098987168514834502) (lf 11074183301)) (node (lf 1400875) (lf 7379454319987958022172) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 85221681266702) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1135037413930401964) (lf 1153056753664835592) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112711552835717) (lf 900827138461597726) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362412049) (lf 9371810767442782191646) (lf 4362412049) (lf 4362412049)) (node (lf 129756131049668) (lf 1071946881670430756) (lf 129756131049668) (lf 129756131049668)) (node (lf 135805189939383) (lf 972868788506902542) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532435) (lf 963877534855512118) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 7379517380278345973806) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 1071965573368102982) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 972878684648570902) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552453) (lf 810740295393411088) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 9371909871923351961676) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 1152999579059339272) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 9076626837863919976486) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 105564055535632) (lf 134154915053648) (lf 10134560903)) (node (lf 130303739125925) (lf 7379508363183486566428) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 891797948303196180) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976913) (lf 7231862344203410636812) (lf 7449976913) (lf 7449976913))) (node (node (lf 11745222795) (lf 918826688060915747) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 6715425583125804515368) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1130533259983028262) (lf 5436448785) (lf 5436448785)) (node (lf 1040507) (lf 1071975468100337678) (lf 1040507) (lf 1040507))) (node (node (lf 153935386165268) (lf 918844280247222339) (lf 153935386165268) (lf 153935386165268)) (node (lf 4362543157) (lf 9298122879135705120814) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 134150821412944) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 1062931982679932950) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120685952352403462) (lf 1144008871808172048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 1130512367248523272) (lf 4228309023) (lf 4228309023)) (node (lf 16577847527) (lf 6789140484234552836104) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 1153049059096592422) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1153049060304551992) (lf 1597573)) (node (lf 31338833174537) (lf 1135007169977434128) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559293) (lf 698140415009931276) (lf 17248559293) (lf 17248559293)) (node (lf 128108407095464) (lf 882780299124572168) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 109962438189190) (lf 783715955829489692) (lf 1071986468182671468) (lf 109962438189190)) (node (lf 96218744414351) (lf 7379454321087469649950) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258756) (lf 891797948437413910) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7852679221) (lf 1044912086343876620) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 9298122875837170237480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 1130537659237564472) (lf 16443285653) (lf 16443285653)) (node (lf 14093884496544902529118) (lf 972886381095862292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551816850382935736334) (lf 1144052854756982908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 7527136373262611120182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 1108013062084804712) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 8707610890496253411364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 1062968272469459012) (lf 2483134469)) (node (lf 101716168335497) (lf 1144052852273938448) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940561512599404548) (lf 1130533258238197772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315497005) (lf 1107960283043332104) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143965709) (lf 756694358199435294) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362461225) (lf 7896017198347805163550) (lf 4362461225) (lf 4362461225)) (node (lf 44535388872717) (lf 1130494776941264932) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800663) (lf 9076473702282449567758) (lf 8523800663) (lf 8523800663))) (node (node (lf 810733704834072708) (lf 819754099167117364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 7896107278036934131756) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 1107993270875504708) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 7305649325995941199894) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 774706000279355408) (lf 352291) (lf 352291)) (node (lf 9224227824150015983770) (lf 7896125303430559924288) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 140754334695542) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 118758262308900) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 107213658325008) (lf 1062968272603676742) (lf 1105927)) (node (lf 11611234443) (lf 6420241642551826022428) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 1130531059349127182) (lf 15503794375) (lf 15503794375)) (node (lf 8523735147) (lf 972855594232954892) (lf 8523735147) (lf 8523735147))) (node (node (lf 918828891447050372) (lf 1134996726899245086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908652483279650832) (lf 9371846796239801221150) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 129756131000460) (lf 1130504672680280102) (lf 129756131000460) (lf 129756131000460)) (node (lf 1112522164304265398) (lf 828740402130911246) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 1144014369366499382) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 7379562416274619760686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777865) (lf 1107994370387132486) (lf 1777865) (lf 1777865)) (node (lf 3293453) (lf 7305793441184017317910) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 918826688060915728) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 698136016694919176) (lf 12685058221) (lf 12685058221)) (node (lf 7449944167) (lf 972858892499451912) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 891803991053746214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 112155286593552) (lf 1071984262045827152) (lf 11208351879)) (node (lf 130303739076749) (lf 9371765730346996776988) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 138003206012948) (lf 57729259970569) (lf 57729259970569)) (node (lf 909393) (lf 8560027917512914272268) (lf 909393) (lf 909393))) (node (node (lf 11745353871) (lf 1134999476013858856) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864341) (lf 7084369471799921393704) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151123) (lf 1130538757541249062) (lf 5839151123) (lf 5839151123)) (node (lf 2089211) (lf 1153052356020912142) (lf 2089211) (lf 2089211))) (node (node (lf 253979) (lf 963880284506996808) (lf 253979) (lf 253979)) (node (lf 4362543145) (lf 7379517383576880857140) (lf 4362543145) (lf 4362543145)) (node (lf 137453047988378) (lf 17181925456) (lf 137453047988378) (lf 137453047988378)) (node (lf 3490077) (lf 1062968269382451222) (lf 3490077) (lf 3490077))) (node (node (lf 100616656707719) (lf 900815587817930768) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341855) (lf 138003205914632) (lf 8523341855) (lf 8523341855)) (node (lf 16577781927) (lf 1153011673687425032) (lf 16577781927) (lf 16577781927)) (node (lf 3408215) (lf 882806687403638840) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 972886384317087812) (lf 1597575)) (node (lf 2751766537) (lf 963875879145439248) (lf 2751766537) (lf 2751766537)) (node (lf 581699) (lf 1130494775330652172) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 9002893888271801679880) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 8781713156148537688168) (lf 9597722763)) (node (lf 131403384938639) (lf 7084324430306089467934) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296242312) (lf 138003206029334) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980549875) (lf 1044953870201847820) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154513055892) (lf 1130512371275055172) (lf 134154513055892) (lf 134154513055892)) (node (lf 115457101795695841518534718) (lf 1062930883168305172) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 756690501989793808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 7896107283534492270646) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 1071986464089030764) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 972878685588095012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 9076843027138708570180) (lf 4630814725)) (node (lf 128105521160357) (lf 7084261378811794538524) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369576645) (lf 1130538755796418572) (lf 15369576645) (lf 15369576645)) (node (lf 130307900154029) (lf 1071975467697684488) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 80999653353768227677749252) (lf 783715955963707422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 532527) (lf 7527091324072197799966) (lf 532527) (lf 532527)) (node (lf 100344237589254090412032012) (lf 1130512369127571492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826975260727) (lf 7231862345302922264590) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3691241495) (lf 1135006073083625524) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 9298077842039919706156) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 108862053679174) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 9002749780780306956310) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 864777994168942608) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 9371909865326282195008) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 972854494452875272) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 8707908128071660404772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 95668450738192) (lf 1153049061244076102) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 7379472334386467536924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 140754333843470) (lf 14430036103) (lf 14430036103)) (node (lf 140203773485231) (lf 666609716033650700) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 1144001175226966046) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 9371909846634584522782) (lf 7717969971) (lf 7717969971)) (node (lf 16040648847) (lf 1130512369261789222) (lf 16040648847) (lf 16040648847)) (node (lf 7986913337) (lf 1153029266276384782) (lf 7986913337) (lf 7986913337))) (node (node (lf 963870386419851410) (lf 918839882200645667) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953558581) (lf 9371810776238875213870) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 14496784464) (lf 1007709) (lf 1007709)) (node (lf 3293455) (lf 9076680872263355498518) (lf 3293455) (lf 3293455))) (node (node (lf 8412490009117514285188) (lf 783720896249823248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 1130493675550572552) (lf 16980091053) (lf 16980091053)) (node (lf 7449927719) (lf 7231799291609604079624) (lf 7449927719) (lf 7449927719)) (node (lf 3457353) (lf 1062940778772955174) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13356032135) (lf 117653516083216) (lf 1099008059235991632) (lf 13356032135)) (node (lf 1062944631225090188) (lf 9371810766343270563868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12101532530700077023240) (lf 1130533258775068692) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 860241) (lf 6789149493632830849036) (lf 860241) (lf 860241))) (node (node (lf 44531361898509) (lf 878297596391964716) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 9371765736944066543656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 891813891691561016) (lf 16309215443) (lf 16309215443)) (node (lf 14020088513050675347548) (lf 7305649324896429572116) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 1144024267454660680) (lf 1269899) (lf 1269899)) (node (lf 101717107974313) (lf 9298023803242437673012) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604055) (lf 138004548747372) (lf 8523604055) (lf 8523604055)) (node (lf 3440927) (lf 9076843001849941131286) (lf 3440927) (lf 3440927))) (node (node (lf 127005338427527) (lf 1144009971319816208) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114341567) (lf 1130533257969762312) (lf 17114341567) (lf 17114341567)) (node (lf 860263) (lf 972868788104249352) (lf 860263) (lf 860263)) (node (lf 3539287) (lf 891813886658396216) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 140749837041720) (lf 155655)) (node (lf 2751782949) (lf 963869282075574288) (lf 2751782949) (lf 2751782949)) (node (lf 17114325167) (lf 1107970729612066824) (lf 17114325167) (lf 17114325167)) (node (lf 128108608430249) (lf 7305739390291907379208) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79791760605864921497911300) (lf 139646432993296) (lf 140753863868496) (lf 79791760605864921497911300)) (node (lf 3154468879) (lf 9298077833243826683932) (lf 3154468879) (lf 3154468879)) (node (lf 128107668906183) (lf 140754333892628) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443662515) (lf 1153022669072302092) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 864785697394393132) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 7527172394363048755240) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564352149) (lf 138003206307896) (lf 14564352149) (lf 14564352149)) (node (lf 141304224719085) (lf 972878684514353172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606868) (lf 1135019267223158860) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565532897448) (lf 9371846808334429126708) (lf 105565532897448) (lf 105565532897448)) (node (lf 843877) (lf 17181925592) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 1153055655092715542) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 1044942872669454404) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 1135017065582231568) (lf 3825541129) (lf 3825541129)) (node (lf 1663171) (lf 1130512367516958732) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 9002902895471056437256) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 900827138327379996) (lf 1153055660595642472) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 6715398556030482104350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980235) (lf 1130534358420930582) (lf 13758980235) (lf 13758980235)) (node (lf 16980549813) (lf 9076861010750892507148) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 7527091331768779194412) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1044942876092203076) (lf 65426780905495) (lf 65426780905495)) (node (lf 1148555360443678910) (lf 1153049057888632852) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12953313437) (lf 864776894657298448) (lf 12953313437) (lf 12953313437)) (node (lf 2056383) (lf 9298122883533751631926) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 1130538762238869612) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 972885282657959972) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 1044943972181082182) (lf 10000375941)) (node (lf 1044928033423917192) (lf 6346436651858344083484) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630279) (lf 828747553117241358) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598604) (lf 1153049057083326472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835723) (lf 864780749256523806) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362444817) (lf 7527136360068471586846) (lf 4362444817) (lf 4362444817)) (node (lf 130305886871749) (lf 1130531060825522212) (lf 130305886871749) (lf 130305886871749)) (node (lf 140204310323415) (lf 8781388847497343172622) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47832446984211) (lf 900827140072210486) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968418967) (lf 7379508373079091216430) (lf 135801968418967) (lf 135801968418967)) (node (lf 972895731106496662) (lf 1130531063107223622) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3383707) (lf 9076545764274534137878) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 1144001175226662928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 9298122893429356281928) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 639585919246123016) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 1153055656032239652) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 100066497314832) (lf 127557845188688) (lf 4764917767)) (node (lf 7315234829) (lf 7379481341585722294300) (lf 7315234829) (lf 7315234829)) (node (lf 57729259987013) (lf 1130504671472320532) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 9076473701182937939980) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448981879765196806) (lf 819747502097350696) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16308953267) (lf 6715398561528040243240) (lf 16308953267) (lf 16308953267)) (node (lf 130855441318030) (lf 1044926383417786406) (lf 130855441318030) (lf 130855441318030)) (node (lf 206716105719864) (lf 1062927584633421838) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 3825393685) (lf 1144019869408149568) (lf 3825393685) (lf 3825393685)) (node (lf 3825655849) (lf 7896125293534955274286) (lf 3825655849) (lf 3825655849)) (node (lf 614427) (lf 138004547862608) (lf 614427) (lf 614427)) (node (lf 3424537) (lf 1153030366324899862) (lf 3424537) (lf 3424537))) (node (node (lf 88858040197222780681601030) (lf 918828887084204048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592287) (lf 882790748243132424) (lf 4362592287) (lf 4362592287)) (node (lf 16577798375) (lf 9076473698983914684424) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 1098997067475222566) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1098997068683182136) (lf 1138821)) (node (lf 3825541159) (lf 900819985864507408) (lf 3825541159) (lf 3825541159)) (node (lf 17248559295) (lf 698136016963354636) (lf 17248559295) (lf 17248559295)) (node (lf 1049465172316979368) (lf 9076626821371245559816) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 109960357789828) (lf 756694358065217564) (lf 1099005866923688040) (lf 109960357789828)) (node (lf 7449468943) (lf 6420223629252828135454) (lf 7449468943) (lf 7449468943)) (node (lf 119310502109321) (lf 1130504671606538262) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224480056519836713138) (lf 972886380558991372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 963864889196724268) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 7896125290236420390952) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449541) (lf 1130533261190987832) (lf 16443449541) (lf 16443449541)) (node (lf 1153060609606910140) (lf 8560172037099036901396) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12684861581) (lf 1135024764781297750) (lf 12684861581) (lf 12684861581)) (node (lf 516147) (lf 9371909858729212428340) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 1130534363923857512) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 7305658340891777351716) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1107993268392165444) (lf 2483101701)) (node (lf 101716168335525) (lf 1144026463994478608) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953832472922519257092) (lf 1044920335097200652) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693645) (lf 1062924286098538504) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143932939) (lf 1144003926019784732) (lf 9076897092324469669996) (lf 42333143932939)) (node (lf 4362461229) (lf 6715425577628246376478) (lf 4362461229) (lf 4362461229)) (node (lf 1679437) (lf 140747891458070) (lf 1679437) (lf 1679437)) (node (lf 8523800691) (lf 8559955861018387841038) (lf 8523800691) (lf 8523800691))) (node (node (lf 10537312389) (lf 1135002774548742190) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 7896071249239915102252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 1071964473856475204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304291885248) (lf 6125057705276382412822) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 12886196380) (lf 1134992876326060048) (lf 12886196380) (lf 12886196380)) (node (lf 1400987) (lf 7896107289032050409536) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 140754334629998) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 8560181053094384680996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 85766403489808) (lf 1107994367903793222) (lf 13221666949)) (node (lf 3154485291) (lf 7527028272577902870556) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 137998239399950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298226494919463764140) (lf 6051171644292049518604) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552966797) (lf 918821190502998046) (lf 112711552966797) (lf 112711552966797)) (node (lf 532521) (lf 7527172388865490616350) (lf 532521) (lf 532521)) (node (lf 112713499443340) (lf 1107975678689460260) (lf 112713499443340) (lf 112713499443340)) (node (lf 1144050111280365782) (lf 1153012773601722382) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782145171) (lf 1135007172595253302) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 7527091332868290822190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777879) (lf 1130534361642156102) (lf 1777879) (lf 1777879)) (node (lf 3326217) (lf 8560117995003019984918) (lf 3326217) (lf 3326217))) (node (node (lf 125905692598437) (lf 819747494782369808) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 9372081008709192351820) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 6051198663690790535176) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 1153022670817132582) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 105557613084688) (lf 135254426697808) (lf 11208302727)) (node (lf 130303739125901) (lf 9371756723147742019612) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 1130512368053829652) (lf 57729259986953) (lf 57729259986953)) (node (lf 909421) (lf 7305649320498383061004) (lf 909421) (lf 909421))) (node (node (lf 96217938911367) (lf 918841537642201128) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412501) (lf 7084360464600666636328) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 1071947981182058534) (lf 5436416017) (lf 5436416017)) (node (lf 1007731) (lf 8707908115977032499214) (lf 1007731) (lf 1007731))) (node (node (lf 153935386165256) (lf 918844288233209928) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362543157) (lf 9371909855430677545006) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 138005084799056) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 1107967979624726550) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 810743593928343568) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341879) (lf 85221278613512) (lf 8523341879) (lf 8523341879)) (node (lf 16040911047) (lf 972867688592605192) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 9076861025044543668262) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 9076861034940148318264) (lf 1138823)) (node (lf 57728185999399) (lf 1144014369366392848) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 738675560435449868) (lf 17248559289) (lf 17248559289)) (node (lf 7449976939) (lf 972885280778911752) (lf 7449976939) (lf 7449976939))) (node (node (lf 109962438189188) (lf 783712101566103580) (lf 1108015265201700972) (lf 109962438189188)) (node (lf 131403384971431) (lf 7527028273677414498334) (lf 131403384971431) (lf 131403384971431)) (node (lf 972888033719779464) (lf 1130512368188047382) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8389566517) (lf 1062926485121794060) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1144008874291871788) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 9371909852132142661672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154915823812) (lf 1130538758749208632) (lf 134154915823812) (lf 134154915823812)) (node (lf 14093884496544902529086) (lf 1153030366190682132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551960965571011592206) (lf 1144052852273938499) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564861) (lf 7896071254737473241142) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1130538761970434152) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 9076545771971115532324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 1098997069488488516) (lf 4630618117)) (node (lf 128105521160359) (lf 6198817663272125448220) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758963909) (lf 1071941932861472780) (lf 13758963909) (lf 13758963909)) (node (lf 68726792233005) (lf 140746615816200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217707533) (lf 878294296917508126) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154452497) (lf 9297969747952281223198) (lf 3154452497) (lf 3154452497)) (node (lf 59928820162573) (lf 828752501791981604) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523800631) (lf 1153003977508569102) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 864790095440904244) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 9298059827641410191404) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1130538759554515012) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 972867689532129302) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 783713199668314128) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 9298077853035035983936) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 5239505895649074839560) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 140748494864420) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 94568939094032) (lf 1098997069622706246) (lf 1006706695)) (node (lf 15772000427) (lf 6641602571436743295004) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 1062934733740933134) (lf 13490512007) (lf 13490512007)) (node (lf 8523735143) (lf 1152999579327774732) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828892453707914) (lf 1134993975838007326) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 7896125284738862252062) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 882796796832153638) (lf 16040681671) (lf 16040681671)) (node (lf 1144050110474928310) (lf 972878684111699982) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782145159) (lf 1144021519950659638) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 7527136368864564609070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 1130538759688732742) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 882787995705966614) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 963862685005709328) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 698139315229851656) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 1153002877594271752) (lf 7047274567) (lf 7047274567)) (node (lf 3375433) (lf 972886382303821862) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 112155286855696) (lf 1108013059601662032) (lf 13355835527)) (node (lf 130304812884109) (lf 7379562406379015110684) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874249) (lf 1044920335634071572) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726417) (lf 8707601870102859120652) (lf 7315726417) (lf 7315726417))) (node (node (lf 783713206178758790) (lf 1144006675268616232) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 7379517376979811090472) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761491) (lf 140754334040102) (lf 1761491) (lf 1761491)) (node (lf 2056435) (lf 675621313334919188) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 1135017068199903304) (lf 1286299) (lf 1286299)) (node (lf 532537) (lf 7896026217641687826484) (lf 532537) (lf 532537)) (node (lf 8389369933) (lf 127557845606504) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 1071975468637208598) (lf 3522845) (lf 3522845))) (node (node (lf 127005875314855) (lf 918829986595848208) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 1044920334828765192) (lf 12953575607) (lf 12953575607)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 972885284000137272) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 8560181070686570725444) (lf 1204363)) (node (lf 7046766629) (lf 1135012667535654928) (lf 7046766629) (lf 7046766629)) (node (lf 614467) (lf 828747552983023628) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 1153029265873731592) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 864780749122306076) (lf 9003074085033454960744) (lf 11476770955)) (node (lf 131404458745999) (lf 7379472335485979164702) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 1044920335768289302) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 1062968268711362572) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 864786790463569966) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7379508371979579588652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154915709076) (lf 107762542051396) (lf 134154915709076) (lf 134154915709076)) (node (lf 141304358953199) (lf 1098959680724140052) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546511) (lf 774704900767711248) (lf 10671546511) (lf 10671546511)) (node (lf 2056381) (lf 9298059833138968330294) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1130534364192292972) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 8560118002699601379364) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 1153049061109858372) (lf 9463472261)) (node (lf 128104447385737) (lf 7379409283991684235292) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495621) (lf 140754333827084) (lf 13490495621) (lf 13490495621)) (node (lf 139104127590605) (lf 1108004264716713992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000833945388945089052676) (lf 783713201077731358) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 385041) (lf 7896026205547059920926) (lf 385041) (lf 385041)) (node (lf 100344827885064449117683724) (lf 118758262923300) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826975031351) (lf 7305649321597894688782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838725143) (lf 1144013272338382900) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669479) (lf 9371864818334892130348) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 138001997496390) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 9076536757075279380502) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 900806791724777488) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 9372081002112122585152) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 8781695104366632828964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543626759) (lf 95662008287248) (lf 9076861042636729712710) (lf 1543626759)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 1130485979774369812) (lf 15503777927) (lf 15503777927)) (node (lf 16040943791) (lf 972858892767887372) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603766799) (lf 774711505823563816) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 9372080983420424912926) (lf 12282405043) (lf 12282405043)) (node (lf 15973564614) (lf 91269867634726) (lf 15973564614) (lf 15973564614)) (node (lf 7986815033) (lf 891790796914212878) (lf 7986815033) (lf 7986815033))) (node (node (lf 963870385950048390) (lf 918839882200670272) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 7527172397661583638574) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 16846094416) (lf 778323) (lf 778323)) (node (lf 3195157) (lf 1153029266813255702) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 810742494416699408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091037) (lf 747682759421771784) (lf 16980091037) (lf 16980091037)) (node (lf 7986798663) (lf 7305586267904576503816) (lf 7986798663) (lf 7986798663)) (node (lf 3539273) (lf 1071947978161913894) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1122313) (lf 138549404860432) (lf 1108015258624950352) (lf 1122313)) (node (lf 1062952877763674252) (lf 7527172387765978988572) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12101532530700077006856) (lf 1071941933398343700) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1657385143260479568) (lf 7305739392490930634764) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1140973577) (lf 810742501865848876) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740197) (lf 7379562412976084877352) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1130512370469748792) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 8560027921910960783380) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 1144024264971190339) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 9371810779537410097204) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054815) (lf 130856380489838) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 1153049058022850582) (lf 3490079) (lf 3490079))) (node (node (lf 8486285992611741450374) (lf 819754091852234768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 1071941932593037320) (lf 12819292335) (lf 12819292335)) (node (lf 860261) (lf 8560036922513145774088) (lf 860261) (lf 860261)) (node (lf 3359067) (lf 972886383511781432) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 1044953873154637880) (lf 155659)) (node (lf 31338833174565) (lf 1135006070465789968) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325151) (lf 1130538755527983112) (lf 17114325151) (lf 17114325151)) (node (lf 128108474212521) (lf 828737103596027912) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261111943) (lf 734173611149213724) (lf 140753998102608) (lf 110512261111943)) (node (lf 3154436111) (lf 9371864809538799108124) (lf 3154436111) (lf 3154436111)) (node (lf 119310502125705) (lf 738675561106538518) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577880275) (lf 972885281047347212) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957261) (lf 864785690951942188) (lf 5435957261) (lf 5435957261)) (node (lf 134702322573461) (lf 7896107275837910876200) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443400389) (lf 1044936279022436408) (lf 16443400389) (lf 16443400389)) (node (lf 141304224653501) (lf 1153022669609173012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478164998020038606860) (lf 1135019264605519939) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105565532881064) (lf 9298077846437966217268) (lf 105565532881064) (lf 105565532881064)) (node (lf 843843) (lf 1062977065811017832) (lf 843843) (lf 843843)) (node (lf 3260709) (lf 1153056754604359702) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1062957271447371844) (lf 1089541)) (node (lf 7046897705) (lf 1144024264971190288) (lf 7046897705) (lf 7046897705)) (node (lf 1728707) (lf 85221547048972) (lf 1728707) (lf 1728707)) (node (lf 8389501035) (lf 1153030365385375752) (lf 8389501035) (lf 8389501035))) (node (node (lf 1155085) (lf 918820090991370268) (lf 1153056760107286632) (lf 1155085)) (node (lf 1071961176664227982) (lf 7084333437505344225310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925323) (lf 1130537656955863062) (lf 1925323) (lf 1925323)) (node (lf 16443547829) (lf 1153051256375050252) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537312403) (lf 918829986596020270) (lf 10537312403) (lf 10537312403)) (node (lf 65424633159703) (lf 7896026213243641315372) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672326) (lf 1130531062973005892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067261) (lf 9076861015148939018260) (lf 17249067261) (lf 17249067261))) (node (node (lf 1302685) (lf 900805692213133328) (lf 1302685) (lf 1302685)) (node (lf 1466539) (lf 9371909859828724056118) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 140754334613612) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 8560172045895129923620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 1062958370958999622) (lf 11074117765)) (node (lf 1044936279962468488) (lf 6715371533333206204444) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 56630687899719) (lf 882790748645785614) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135037413930598572) (lf 9076861008551869251592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049477) (lf 864777994370547742) (lf 95118293049477) (lf 95118293049477)) (node (lf 532525) (lf 7896071241543333707806) (lf 532525) (lf 532525)) (node (lf 112713566560397) (lf 1062939682415673380) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204310323383) (lf 9002749776382260445198) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447049751) (lf 963870386754863158) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 7527082325669036064814) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068054) (lf 1062958374113345606) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 1153012774138593302) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 774711497837576208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107757) (lf 9371909869724328706120) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 972855593964519432) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 972878685722312742) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 100060054863888) (lf 129756868477008) (lf 4765048839)) (node (lf 59926403915789) (lf 7895990175650529263644) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 882790749048438804) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983726) (lf 1153003977374351372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911371) (lf 900812295390167080) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 7084333443002902364200) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 1130531060959739942) (lf 5436448841) (lf 5436448841)) (node (lf 206715971502136) (lf 140747018469390) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 3825393673) (lf 1144019866924638272) (lf 3825393673) (lf 3825393673)) (node (lf 3825655849) (lf 9298077843139431333934) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608356753915930) (lf 130852286480464) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490073) (lf 118757322784790) (lf 3490073) (lf 3490073))) (node (node (lf 88859811084653856798556166) (lf 963864884028997648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523358271) (lf 1130511267736879112) (lf 8523358271) (lf 8523358271)) (node (lf 15638257863) (lf 1153003977105915912) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 1108004266729979942) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1108004267937939512) (lf 1204357)) (node (lf 2751782921) (lf 918834384642424848) (lf 2751782921) (lf 2751782921)) (node (lf 12953559225) (lf 698139315498287116) (lf 12953559225) (lf 12953559225)) (node (lf 1049465172316979368) (lf 1153022668803866632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 900812293645844612) (lf 774708756574732316) (lf 1108013066178445416) (lf 900812293645844612)) (node (lf 25841409253391) (lf 6715371534432717832222) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 882790749182656534) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 1153030365653811212) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 963877534184423468) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 9298077839840896450600) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564237461) (lf 1071957876786708536) (lf 14564237461) (lf 14564237461)) (node (lf 1139548161054703804) (lf 1153029266679037972) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 846763051944411276) (lf 1135024762163740739) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1007679) (lf 9372080995515052818484) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 1099005862830047336) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 972868789983297572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 140750642348100) (lf 4630585349)) (node (lf 92919941079177) (lf 1135024762163740688) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 1130531059214909452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501005) (lf 1071931485487497224) (lf 8389501005) (lf 8389501005))) (node (node (lf 15944059559941) (lf 1144000075715338268) (lf 1153056760375722092) (lf 15944059559941)) (node (lf 3154485265) (lf 7084360459103108497438) (lf 3154485265) (lf 3154485265)) (node (lf 51132727140421) (lf 140754333909014) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986896983) (lf 1153002877996924942) (lf 7986896983) (lf 7986896983))) (node (node (lf 12147990677) (lf 1135002771931029550) (lf 12147990677) (lf 12147990677)) (node (lf 93696104703966975552176150) (lf 9298023798844391161900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248573974) (lf 1130534361507938372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162371) (lf 6789140491931134230550) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 1144000075715018768) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 9298059838636526469184) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 1130538762775740532) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 8707755005684329529380) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 89620801110032) (lf 140750776565830) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 7895963154052764991516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027736550504384708614) (lf 118757658837006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413527748780) (lf 6789041407241773760524) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 774704907278172292) (lf 918841536971112478) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 335889) (lf 7896107270340352737310) (lf 335889) (lf 335889)) (node (lf 129756131049612) (lf 140754334023716) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144050111280365750) (lf 7231952417295469838350) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100615985488007) (lf 1135014320695902262) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 7896026214343152943150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 1098987171132375110) (lf 14564384969) (lf 14564384969)) (node (lf 3195149) (lf 9076626829067826954262) (lf 3195149) (lf 3195149))) (node (node (lf 99517145063557) (lf 864783491727163408) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 9372081014206750490710) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 6124985639985762959368) (lf 15369543845) (lf 15369543845)) (node (lf 3227975) (lf 882796791798988838) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 109955995164688) (lf 17181638736) (lf 13355786375)) (node (lf 103915460010125) (lf 7379517370382741323804) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 85222083919892) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944145) (lf 738667310071709708) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671480967) (lf 963862685005930536) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 7379508369780556333096) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513254010118275088) (lf 1130534359494672422) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1007723) (lf 1153049057485979662) (lf 1007723) (lf 1007723))) (node (node (lf 153935386148872) (lf 963880277192015907) (lf 153935386148872) (lf 153935386148872)) (node (lf 3825639465) (lf 9372080992216517935150) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 138005219033168) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 140747555340310) (lf 3440925) (lf 3440925))) (node (node (lf 96218610196615) (lf 819750793317302288) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228243487) (lf 137997836746760) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 8560027915313891016712) (lf 16040911015) (lf 16040911015)) (node (lf 3342673) (lf 1153052357631524902) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1153055657374416952) (lf 1204359)) (node (lf 57727112241161) (lf 900825483422728208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 1130493675819008012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 109412288176133265261412394) (lf 8560172030501967134728) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1006739467) (lf 878297595318222876) (lf 1108019663248212084) (lf 1006739467)) (node (lf 105015105872015) (lf 7895963155152276619294) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044945627757707400) (lf 85222218137622) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852564533) (lf 1107962482066587660) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 810743601377476654) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 9372080988917983051816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118761350267028) (lf 140754334187576) (lf 118761350267028) (lf 118761350267028)) (node (lf 14093884496544902398014) (lf 118757188567060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399830) (lf 1144052856904466556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 9371810780636921724982) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 140753058881640) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 1153012775078117412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 1108004268743245892) (lf 2483200005)) (node (lf 128104447402121) (lf 6346391615862070296604) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907840344261) (lf 1130534357749841932) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127639757) (lf 1044953869933412360) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143932933) (lf 774708756708950046) (lf 42333143932933) (lf 42333143932933)) (node (lf 385065) (lf 7084369466302363254814) (lf 385065) (lf 385065)) (node (lf 59928551661581) (lf 882795697320525860) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798679) (lf 6125057700878335901710) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080563219) (lf 864790088998453300) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091735) (lf 9371846803936382615596) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 140750642962500) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 8560027923010472411158) (lf 3227907) (lf 3227907))) (node (node (lf 1351843) (lf 810734797835190288) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 9371864829330008408128) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 6789032397843495747592) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 1044953871812460580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 94562496643088) (lf 1108004268877463622) (lf 1543577607)) (node (lf 11745452171) (lf 6715389547731715719196) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 1071941932995690510) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735087) (lf 6051198665889813790732) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046286980775231620) (lf 1135014319085289502) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 9298077834343338311710) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 1130511269750145062) (lf 13624729743) (lf 13624729743)) (node (lf 9372058511608756486326) (lf 882783597659455502) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 819742003734659206) (lf 900825483422752832) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 7896071250339426730030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 140750777180230) (lf 761939) (lf 761939)) (node (lf 3211535) (lf 972885281718435862) (lf 3211535) (lf 3211535))) (node (node (lf 125906229436549) (lf 1134999473395925008) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091061) (lf 698140414741495816) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 6124994647185017716744) (lf 7047274535) (lf 7047274535)) (node (lf 3408201) (lf 1153030367398641702) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208417415) (lf 112163272884240) (lf 140753058463824) (lf 11208417415)) (node (lf 846771849111306380) (lf 7527136358968959959068) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101532530700077023300) (lf 1130531059751780372) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 893033) (lf 8781388846397831544844) (lf 893033) (lf 893033))) (node (node (lf 9346855575561) (lf 1144021519011135528) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 7896026211044618059816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1990867) (lf 882806692436803640) (lf 1990867) (lf 1990867)) (node (lf 2056427) (lf 972859992816402452) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 1135017065582231619) (lf 1302683) (lf 1302683)) (node (lf 466985) (lf 7379562419573154644020) (lf 466985) (lf 466985)) (node (lf 6241755165) (lf 138004280311912) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 1108004265656238102) (lf 3359007) (lf 3359007))) (node (node (lf 100617059360903) (lf 963865983540641808) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 1130531058946473992) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266164902) (lf 7305658325498614562824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473751) (lf 8560172056890246201400) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 9002902928456405270596) (lf 1335435)) (node (lf 31338833158153) (lf 1144019866924613648) (lf 31338833158153) (lf 31338833158153)) (node (lf 680003) (lf 1130504670935449612) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 891787498379329544) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 864776894858919964) (lf 9076861061328427384936) (lf 13624254603)) (node (lf 855780147877691534) (lf 7527046288075924013086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7181279307) (lf 1130531059885998102) (lf 7181279307) (lf 7181279307)) (node (lf 16443662517) (lf 1071975467966119948) (lf 16443662517) (lf 16443662517))) (node (node (lf 1946329107) (lf 900815593925050414) (lf 1946329107) (lf 1946329107)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 138001863278660) (lf 1761367) (lf 1761367)) (node (lf 1153061709118619886) (lf 140747421122580) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12819095703) (lf 783712100156669968) (lf 12819095703) (lf 12819095703)) (node (lf 1564851) (lf 9371846809433940754486) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 1099008061853302892) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 9076626836764408348708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 9076861041537218084932) (lf 10000343173)) (node (lf 128105521160329) (lf 7526983236581629083676) (lf 128105521160329) (lf 128105521160329)) (node (lf 15369609413) (lf 698140415144149006) (lf 15369609413) (lf 15369609413)) (node (lf 139104127590573) (lf 140751984984072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017446539126980612) (lf 810737553727979550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362444841) (lf 9297978755151535980574) (lf 4362444841) (lf 4362444841)) (node (lf 100344827939109294114947084) (lf 1044925280483049499) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140204310421719) (lf 972867688995258382) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5838659591) (lf 1144013269854871604) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669463) (lf 9371909854331165917228) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 118760544624710) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 1153011674626949142) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 918821190502694928) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 7896125307828606435400) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 8707493781512778776584) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 9076843009546522525732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 107214061027344) (lf 1153051260267364422) (lf 2617368583)) (node (lf 3020251173) (lf 7895981168451274506268) (lf 3020251173) (lf 3020251173)) (node (lf 8486466154191170060422) (lf 738675560972320788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718439) (lf 8559955859918876213260) (lf 17114718439) (lf 17114718439))) (node (node (lf 81604190059559036492267526) (lf 878296496611885096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 6420241649148895789096) (lf 12148170899) (lf 12148170899)) (node (lf 13557612686) (lf 137999850012710) (lf 13557612686) (lf 13557612686)) (node (lf 7852597305) (lf 972886380693209102) (lf 7852597305) (lf 7852597305))) (node (node (lf 963870386419851398) (lf 963875879145463872) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655861) (lf 7896107279136445759534) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 127553751547984) (lf 778315) (lf 778315)) (node (lf 3277077) (lf 891795194960723990) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113556504708) (lf 819749693805658128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 675614716265152520) (lf 7986798631) (lf 7986798631)) (node (lf 3375437) (lf 140748629082150) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2751602697) (lf 138546787147792) (lf 140753326932048) (lf 2751602697)) (node (lf 8707709974640019669132) (lf 7896107269240841109532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 1130537656821645332) (lf 119310502125765) (lf 119310502125765)) (node (lf 111830139851395719213236274) (lf 828739302619283468) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 44531361898505) (lf 810742495423397932) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740181) (lf 7527136365566029725736) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 101165472284728) (lf 16309182611) (lf 16309182611)) (node (lf 14020088513050675216444) (lf 747678907372978196) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537050976269) (lf 1144024269602144328) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288703145) (lf 7527172400960118521908) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523603999) (lf 138005085618292) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 9076861016248450646038) (lf 3522847) (lf 3522847))) (node (node (lf 8486322021408760414342) (lf 864790088797028368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 1130534357481406472) (lf 12819292319) (lf 12819292319)) (node (lf 860233) (lf 8707610875103090622472) (lf 860233) (lf 860233)) (node (lf 3391835) (lf 1153030368606601272) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493634283b2a4971c14396434386860d241d952498b0a46c2406c82f101a162a923c5bd0406182a922c1b903fd490e2f3848124831704307523f8f9a46aa91ec1b100b246be2ef91aea477186432452398902182291bc33d03fd48d62f38485246716f4304523184ba1922917c5e1236148b611a860aa45710640178430a4531db43bc522784b20eca8cad1950f8548960d885df064e07a2224c41b0cce167c224851f0d99488e0d885e103d1453e2f4914ea44300ac8d8521f850e079a90ec7b30fa646aa90dd10f0f99486636886d30bd6457a90bc8070f2548563e587c09f6b16047da52138b3e199a908c5350ae5483e14481e6a41b10642db8430a4171d34904c7b30fa6112a903c41b0891481627a8546a4071a042e585a8a4031064417802f0f8610c28ffc045031246ea8f6c32723d939be01680291cdd47f62ee852508991d2e403874aa3f701ac04843558be201bc22f435386a60e7c1aa51f98b7e183a8f6c1b123d947de020806f012147d63c88759903e1d628f9c53908bd47c6007800b02ad47be0058158a3db175c03181e8a3d708fc18ec49101250c6618e8397063144562288542a21b01ec886415f880a44520adc15f002e056a8f4c4a109bd193e08781328c97193c2c7864aa3cf173c0ef51e58a1215ca8f1c09b019d478634086a8a3bf1a042e586a884030ffc2018200a3bb0ff41a651db8b4e00928e8d1d120c9476608781589d433a8474051d78b1a163c33351d5a0d241943349066a3a7171c87d4ea19d421b7c74d47cb905a1f2c22541c3835e00cc13381c2a3a341ac36f9000a39f1a048e051cd825e0c5a8e5c09b01e91b5604d80d28da31b442cc86d4a39306e48e3c5f3040147161fb91188f6321241c987bf0f61470e19688450f4f209c3d351c18bd61c7436751bf89fe46f60938518a377026c06851b982f605d406851b789ee1a328dac1bb04a600928d9c71d0ccd46c602d9190a35f0c8c0f451ad803216a28d5c5e10897106c22551a9a12e1b7c80751a78836019c22651a585ba0eca8d1c6db200d46861cd83ad04ed467e0dc85ef0b5146763de87468f1b11ac3c6519b846617bc03681fca33301a40505197810a1e0e3c19195905e1d223ccc81f0f311e363c6918f0109464e8bb87eaa323106c22580850f96463e4168746a31b1b646b7518b88ea11a45f5518984a20a7a8c3c66501ea137a8c2c5a90dea1a1c2b9478d883606c43c687cb03d21ae42265183891618228c0c5e30c1545fe1b48375172145f61dd840aa2f720dc412c6e30e7b1cf4412442f883210ba8bcc78122ef20b43e551758ae213328b9c1af03851bf637486fca2e301ac04646fb8dd21bea8b7c6e907861bf28b4c6f522d145b620c85af08de10ba8b5c7510f0945a634185728143094405080f4a2cf1a9438540d9880e1c8a06ac0d5001a03628b2c4350999458e37986c90e4145860b983eb0276065a386c6a10d3616a231ac6eb0d661c4a2acc3c70c6a1c02261c6f307f61ca439085eb07a21c3430c8734897b12f42ac84c2a2bf1bcc394915d87f61c8a8adc57d02e604f40ca91598a56455e884877aa2ab129c37b86590e460e8431147358de21c2c38686810b8a16a204ac1b700821734187823903b9024e04a800b01251cce00487350e651d964138764a2a7101439251518b8608c4306514f83720cec11a81fea29b16c40e1514b8a6e117a8a4c5070ae5442e1a5910a8527028414980f4a28f0b941d9514585ba0d3a8a0c19d228203d28a1d00120ca1b748365141803a056289fc10f02b91c963798724a27b10840db804f004944ee27a8572a273045c0ae513784a209da3aec82f0eb944d629f857298b3316462b8572a267173c02784428f8f201c3e35131833a055c00e80f4a25f20bc3c1510b8d021b4a3c5c11107651cee39d878a814b05ec0524777a2161dda896c5ed0bea0a82895c4a1099944a60e58024a24f1944152512583720802891c11502ad44860878156a23f04b40938024a23b167c354511b81e6446612882a4a22f0d6420b51158de619943915113837217d410048138f8a1d4640f87508ebf204c3af51118de21c32887c82f0f8544362fa81fe8fe321043f8510b908220c23fcc8090ff1442639e87f4a20f1f1c4038788a20b0f3487351038f3e209c3b7510185a20aec4f950ff87ce0fc45a950fd8d2a0f0c37f50fb8c32191a87cc251054143de2f286088c27094432081cd04f11846308858d0c2543d63a0883aa1e7029c31290e6a1e317ac36748178262110428e473f8e7e205a868c3c521a143be41f8830a1c30f0487050ed86ae43ae1d382a8a1d306ec0de83b2a1cf094413e50e5894a15ca871c6f107b6190c38750c38dd2430a870c6e90af21a5437f50dfa18a102a86ec7b70edb20d43b650db839243661e982768f3b20d43ce50d7884a109c2b950d585fa432a869c11d0d1e1462868c5790c621c02867c2dd219543361de83bb1501432e12883d3076543260b885790309431e16382d113c5431641987b68e8b1d143f8852aa18715e437f480b8f021ef6416878c8e871d0c3de47318e62202c2c550c1880a0fdc39650bf821e009285ec4f50a3120ce41a8832a1771ed485cc8410eed42de423877d90121df241fc841107d42d6053827ca1670f4c13c4773907e21043da47418e821dca858c4a709b9) (ReplayFast.packedGroup 6 0x4a9c42092ed0ba21c9473b8ec10cde3b1273bcf9501f639cc3378e769f2b01ac101831f25ee288c51391f50d663e5297bd2e31cd603ec04b92f712df25bc7d6846f1f454bde22f88410ba24b6c02f81e90f2203863ac80e09cd739cc2378e6aa5eb1ed420552f3a21e10c2978c4a909c14bbe02f82870bae079a976c5ed08bd4bae7ce84691f314ba676084691d794b9e898867b253a118c8678fa6a5c73b042378ebaa5b73e442378f8aa3eb017c14381e723ea03927dec67b0ce63ef28c1d1ab1987485c9114cbf896645b24b7c46908c63e9a450d2e31d7e487c7c74523806212cc216428b80c2487a0bfd1832355042e20d81351d8232fc6618fbf1ce63bf403085dd012e00c422587cf0fa61d6407180e1050a0a2c0c8815902161ce40da896f0a46065c3bc8393076a05fc0c788a0a563171c221529d8cf619e47dd52898ad2137a931cebd1f1a3bec73681b1050e017c018809701c61d5c3ac879103ca079c18f858702ba042c399521fa35617841439182a407038c8fa81e6a3fb3eac2348fb6a34746ac2f08287041a460e3e9879503cd459e113820d1f2145362f781fca2833eac2318fa4a26319ec7d650fd863e056a868cefd08d23bea420c5f508bd20d62f3845e889317ac224478d8bbe1e32417c04525b520b6245929c904f01c4898481f80e2450240dc0552561206602c921e90231084901480f80ce498a404c41b23f9201e0339288900b1b648d14803835e45322acc6e90ab11ffe37891668987130c8af46358af618d23fec5c1230506160b88184832705cc0c9419982e60662381c6e90e0507060d781c0838f06bc0e341c5835e07120c3c171030d06060b88180830705c40c1442d883210b2219c4190865066e0b9819a832f05cc0cb419582e606520f5c1b103d507960d881e4889b106c22641e78362079a38ac6eb0e291c6e375871a8e2f1bac38b47138dd61c4a3f3c6e921a11efe37490fc8dff1ba437f444f8836113a380c6e90e011c6637587188f571efc3d5477f8f7e1dfa3bac7bf0ee91da63df87688f6720243f3476790121d9a39cc7b30e711d363d9874c8fa3201c3e8475b900e1d6a3a9c8070ea51f9640c87e48fb720643ed47d9904e1f623cfc8270f3d19fe41a867e8c2f20d430b4737906a1cda1c9c83507251f8641a87e08f2f21043cb47a390821e8a3f6c81f0fd91d3e417874e8e5f20b4397467f903619fa30bc8110c2d162e407858a8acf20142b347af9006159a3cbc7fd0acd1cde3ff856687271ebc1c9424f8f2e093a004c73700111cbe39780088e731ce4004525780c2495a972c06b24f9488e033922286ab108c1aa4201837208028f3c1b723cd46de37a91b6838716d40e151ab80ce46aa8aec6f322b945462f49150852701cc149411b82f2046a346c6f50d19096e0dd825a8e3f1bcc38f47218de61c82391c6f30e4507f60dc81fc831f05d40c741df836e077a0eec1b703b907660db81d883b706dc0ed46238dee188a385c6f10e151c26378870888bf108c22f42e9837a0ba20d1c17703451c3e378870ea1870f2486144438842110a953c5f1254d453e03b914ea2c710048b140d98de60362889c07b222544ce2109132a5c701840338eb6a5c30e9c1d0834ea5bf13d42a14281a5361f0213dc27b07320a0296ec0430906024213ac27507654b6e0c4813325b3007406752d7890e4b5603784230bda117c299c53325794b4e1198092a5a3121c211853706a9497630c8644a337080c04550cf8b8e497214cc3fd219d07fe119806d0372466c2f78295053207fa967c04301154b360368233246d1e563d9879483ff07fc965c33307654b2625084cea58f01a404652bb8bd64aea962c043091a47ea961c619216148262ea9208a583128426e5237837248da95fc1b10522079a95ec4d50ae507a60d881e8a417175490552bb8e3a1b3295cc0f70109471e03b81b90696471a95bc5d5089544360dc910ca56b03ac012520f8362483a959c1171003135c2b947f58a4e159c3fa88271001443619d910ca563175c90f52af8206021291bc5f3246d463e30d85728eab463c3aa52ad8b8a18643828644a55719948a951f380f247ca7dac4d50a0b14142b94fb39f6a3eca954c5e70c114a9e21180790a82117a952c191254705f4950c40903594a7e2308608a53b010c048529b905a1d5294cc501252f12842b95295807e0242949c19d02b11eb642087ad072548e62f39238a43f06c4107921ea5231a04366528f8406024a946c5bd24754a2e2c2844aa5130c84911528783724432942c03f01194876033921d235d4a0e11f8092a50300fc045527f81c61d643e7523fa3ba0ff41d3829e8f871f0c4178067247d49f601e808aa4f717840339208a4f300f404652418bd208dc2479240a4ef15a42a1525d8842012492e527586fe06b2939c53b067e056a938c33f07090bfe18482ff076549be25084e0a35f06c48d7526d83120342935c51f0da149a60c481aca3e7179c21191f2a4cf14cc2b951f3890a47ca932c59b0b3a0092931c41b064e47f49119217a42e1f42930c5dd0895497e21185bd0092120492ec4c90885496e2638572a473170491c521da43a1e5292cc4c70a0215ca218c4190861452e21185e5090a452a92bc5d9089549560c4804501a1494e0f686d0a41348243ca52518bd2182a927c05b0895)) (q (ReplayFast.packedGroup 6 0x3afe92281fd03ba0a640ed4ea98b9e077209bc1370e5d39ce1d0827c9cdb173c0ed4e698912024a726c0410115204e03492ce8fdb00ec21847cf8bae085c0f342958bc2019c144817e85030a6c2f7912483d70a6c8a6410b804a052407a40e587fe0d4205ec5f32215018603080bd1f66042c75f40619f66040407281eb046e01b493e85e903fa0a0c05e848f092211847d9828100c23e947388097096600d4734428181ca07ac05e848f09123e8c11b806d24fa39b401a8fb30966025c2f481fd05061184271829510263ebc30c87cf1e66017414047cf8b7a08dc036927d091239b42478fa3197632e42f481fd248a0ff42308fb306820ecc01a84b3085a1f147d887510e0e02fc12e8646889309b430e8e4c83d745047d980bd08c2039403681eb091a19ec7de85ef02023e9c0308fbf22823ecc05e846101ca07ac246867b1f823ef494e861902023e9c0308445011211243e687cf221e1fb47548e731f4e4a247968efd0a3600e42e28705085a12b4322525387ea105a796cf2d09bd3efe045927d03fa009c73982830503025c259828088933f047de844b0bba3efc38e9253089148560309257051a49fa8a0d23f1f6d44c616e8312a1fb062418c4fad8a260c527c6c2590b513cfe2b484e083d702f47d9867b03d53cb625084a924d93b162b884de9d87165c3224411861610441c34ec18c42393604e825a83d707ac90a8fac83d7121c2448fb68217124408540e581ca3ecc726867b0cf219cc7608ec321a23b12072c0bd1f6603947c78491228103967c68061017a11847d991ab0fa61e542f0828703d60c7c08087cf0eb243f40728e4d02763cb41c284151e7d43f687e80e49f1b02f47d991311f1a12248a0c67b1f21204e2d98097006a099405f8813085d44c67d980bd1c9a4504898921589223eaa8a0c461091201bc241927d228145b62eb821123f94506080867b050e017c7d38e73012e00d425980e30eae443c3a7842f017e161416191fca1fb064487e81eaa1a3178c764c5bd0c153b1e0c781ac9d7b01bc0454ebb896245b275cc4a109953ac620083b29d5312cc2774e6b80d6022a726c0bd08c2080c726849109123e3c75f805f243e3eaa726c0bd0406118491f8ec11f220a2c7d684871f6d25be34392ba914345dc8d540bd9f6602f44b788a100da21047358eb11d7a01948688091004e010c01e803f1d76393475484b322823b042f4816523f23ae476392cd0b6e3b24219921b101145060329214a1a308dc0854e6b91423e54735428181c60a042164f37a21e10ca734ce6901c539ae7d980bd12de45047354f2f8252046a65fc035197d3ade34092ba9cd719ec79b48a1914239ac9458ebd1d6e02f4758896f0126080c11f90d0914339ac4b780bd1f66024c1018f2f051622842c08f969e5f08fc9458f2ea5b7498c567813b1735498e0a0813d157139ae7358ec1247f19ec7d9521783d2485c226520382821132868d30b1d7139ae735896f017a3ecc08090d1261939ae03792ed12de02f47d98e6b22830404868ca23028204f450689bd1e730ffc0d14e77850e079a735cf370cde3ce24b7c093017a25bc7588fb3228239ac9458e770a1e3aa411f81651d7139ae9748ec125c60d542868ec90db23b1a4b7ce6b12de3e5611b809292df39ac0368841228202f47d9896f1f2a010c048823321a139ae7358092a3eb4bf40714fa180863cc62e084429cd745047d985811f2e0404798823f228216047d08e6b040645042c080bd1e7e01749888fb09e63024c7358fb323ea02f47ca820300ba480c04b92e71e61480e901810123f9480e2eb85e11f5947d67c684691f2143464b7850f25d605948684f319ce611a47364e6b81263ecc05e914100de0d5441a92ed08be1744798805d0b1a080c93c91f51cd6040404b92db23fb0a1c90151f5808649bc2214f3b820247d2798cf311e6e3cf428686d91e7545067d99141247e3afa8a0d141008601b44208091046e47f291fcfb324c648fc94191fca627179430752639f6602f491f810124c63cd402e8f9b1f563e3c988c5e1100e47d43c987d1261f04f4227523fa282468e0218f9980de0232797cf991e663e341908101050e283491f89f29e5b018479791a31e594c36796805f1e663cdc108921ea6170c848c1530989c21284983c09f01a14c1611b806d011d4c0e2f29290a6030b8c08d5167a2ce3e741088f88a5ff161421752fd8eb20022798cf3708de3cc297dc51725f315a42665215806a32fc2ea9214a283450403788351f4a11bc7db52f78b8e4b22945c06f1069498e7cd820d1f1d43b625280a49f5332e465d85729f2b3cdc2348f329f170ff487640bd817a024a77dc4b3085d39a63ab8759221e1f3c945842e817b02f411b9171040601ac007815d063e3bec41a803f007a010c7d98f8b23063adc0808e6923d228827c5cebd1cda03ec9314efb80d602f441a917100863ecc8a085811f663ec42318fa89cef3af42318eba817b024c7d980bd021719ec76040bd9cee3ecc0359171008600f4101800f02b206440ae831f25ee00fc05e810123d2080c035831f25ee460c5108e69069619ec0854e699cd212cc7c540bd804e3eb47368fa31df603ec04b84b3197e1f143a880bd024228041bd82dd06263e641e58375142d39de7d9806b22e2010c01e800f02b206440ae83ff08be) (q (ReplayFast.packedGroup 6 0x20bc3ac8e4700b642ba8c8c11105d1096e12d83b2a13f00b4081919726dd3bc641790a909b64174854882f03d63fb42f0909f0eb2391c7788fc3005a016493f907d26b2464284fc82f21521d6472384db20ba11b484f90a90bc64c9a778c82f21521d647238ef108c2136c82e846d213e178c9924ef1a15220bc77890af89b6417284ac5c30c153bc6778909f0b8646048544f7f8a3e0c7c90b4ef18eb2391c778901502d23c9c9a893549de342a441781eb1fda17843ac8e4700b249fc77893191efe425491181e7063e0a0c4135095a15220bc0f5927b1fd93bc61c38415215d07ae03981ea905f1d64723882f1fda425477882092482012c7e14ef1a5d61d647238ef100aa4b9c81f802f263602143a387bd105e3fb473b92eb0eb2391c778805525ce40fc017931b010a1d24887858508614c6e778875901fa391a975d2e7207e1d649758e46a5d3050c39952e7a6864252920d095105e3fb43ac8e470412084c10b8fc3202a4d1c84f50958eb2391c793909526c1488602381daa12b3c9c84a909f105e3fb43ac8e47042e00ac778805501fa4bbc3c9874b26c6021284ac7591c8e00ac4178fed1de2015484a8fc304124c7482e85e101fa39dc3c9874b25d2021284ac23b0b8642a42f187591c8e00ac4178fed1de2015410780fd263a41742f088190c1e1e4c230874b010920be3ac8e472442427c84a9015229e3dfc9209221213e425480a87591c8e42b47e1821b105e4d2a856c04b268d20be910909f212a405411a93490eb2391c77880fd00aa20bc3c4874b010a1184308482fa152488484f9095202a4dc485685b926921d647238ef101fa01549888ea5105e4da284ac7591c8e089498d8fc3005a488484f8ef100aa03f499f8749225e4ce4856816925ce42523f6c5bb0fd94c6e3ac8e472442427c6d28da304624d9498d804b26554d963ac93651c8d4dc62df823523011a1634282e89d7f173c0278ebea6db01dc19d9244a6a3012c2e6831103b948869b887591c8e3bc402a822901fa48849b6903ea44342a4910905d00f636946d19372a4431d6472382291de203f423685d5212a4d44910903ea6a317543ac8e4708da08a477880fd26a148863ac8e470a1e48847935373a12a11fc42084d522754dc63ac93631c8d4dbe2d89310a6db00bc9b5c5af26d302149b3d2f30e91096e310825aa64f1d64723846108ce4c9c306536582ce3dfa9b1c47520f94ae6014805525714d860b49014a6bf08b4886535d8a7211fc420535b895a10ba8a6d14d08610a4614887cea6b31d640848e46a6af0c3409953558dbe42b29a9c5bb08614d4601791b0a69f12fc3d7c7e50f5d3cb61188f2ca41f176c907534d8312478a975c47120f920be9a492eb20ba4c747938045268e3f0c417934ba68640fa417d2eb20ba4c7479385bb038a45cc175825d105d4d263ac8e47004e00b40158fc31e4e4d1e11d85c3268b0c340ee53438a1e425299cc2f126714d062df8608a15342a4339907ca67f1d64723808502ce05a484a8f7f1e4e47cc287905d08ce40fa99ec4ad267716ec21753398b72071299bc46708954cd62dd8efaa667176401481052361128e2518622a6630b741a8532f88c23e8a996c8a10e8d4cae0b48f26a6530a0c07a53278b8240fa98bc085233a079a93fd31724fd4c962e1860ea62f4c5c84f87591c8e083c112821b1fda40547e1914f009649047bf5323a21e10b2990c7d108954c7e2f384850c1d4c763ac8e4702c63dfc8f99094a63701dc79653198eb2391c0b38163202a0c3479353178eb208a472353058902110a0fec5f503f949fe3ac8e4724fe086c7e152eb8eb2391c974c46b20f949fe3ac8e4725d2405493f820f1fd94ba63ac82251c8d49fe10187591c8e08a484f85c3229e07747bf830d2483058c7934759a12a1d6480a924123d6427a3acd09525ae124483e87591d4a041c98b823d24fe3f0c13d8f7f04c247cc8b889e320ba010c231903ea4ff04d483e87591d4a041c96b8359047a08dc7e1827b1fda0d4c130832113bd1d6684a92d7092200f48b88f7f0eb240fc28792e88eb34b5c01e9317047a3f0c01d85bb212a12449828fed24fe1d64975878f225e45cc98681c504ba3c9c175882ea4ff4b5c6d28da3043208347e1927f1fd94c5e84a831d25ad4c5602f880b1ced4ba60b28f26a5af427c920c67b20f93efe02f92e88eb342546d28da30eb2427c2e985d521524b5c82e47598ba24254248907d0eb2080c10c860f0b863f0a3acd0950eb23efc7f685e10bb6417485491f309b63dfc778806306420a1c0f24fbfa12a12442e883591b4a368c0369241046e49fc81f929523f23f0c793831905de2bbc231905d0a9a21023acd095092216146d28da30f1e1e4489787591f7e3fb40369241046e49fc81f92951f864c347934fbfa12a12442f085db20ba42a403791f309b63dfc7788063050e040407192791f7d4c46019826122e54c3601c82ef03894c2e2488041047a47ea97ec51f089d4bae031832103d14ba604b80f923f94b9e2888f26a5c717340ee52cf8a1e0c6294ec3d321cd49fe11e804100da3cb2936c5c303b5495e01d85bb08620bbc8a6c7c90e7607128a0c2611f45449603385e1241d442e45087809f7f025c7524faf8bc618227d3c04101193e96020827a9f4716ec8b98f33a20e10c2796c5e90b86) (ReplayFast.packedGroup 6 0x321c19d815698bf013462f4929981e058c60948fb896a279244bc121163d22463e3843283870e6c1d6827d02f205ec0e19321036e44f49f080251122225c13293e8912f15c426883ad02ea0e8c6188d9b11f60a846748289125202e444b48fb846219c46c3489187360eb413e932102f605e40db80250ae244f42688175121222449eb839b075a09f42b8817b02f24c8489e84d1036e00940df81c307464f5415088faa643070c1cd83ad04fa05e41d1817b2642487c48493d3054206e401293e727b24fa63368c34a7b305d49ec53e7a43e05d444893d7a7ae30c29e9d21f11f723ec3e5857102f205ec48981b9004a108c272521fa43e4f4c618532183860e6c1d6827d0ae205e41d1817b09a2108401281b905421f2c48988fb243e4fa4618521f84c20994663491392260a341438cec922715c42b68c43051231623e5c17b02ee03d20e1c39b075a09f42b88179074605ec489932103860a7c3e593e7036e44f49f0802509a2108c9f68c19181a3084611805f243e11942338c2d047a2f429f6c26527da23ea9f3c3a307360eb413e891303860a7c990857102f205ec9f4826527ce23ec012842109a24fb648484b727d733541438c46a7d330646068c15050e098c47d53e787460e6c1d6827d1226070c14f932104ca23ec15e88548f97244c3e58265056e23ea9f0c17902f64f823e5c20327cd070e990839b075a09f44898571099e070c10187cb27cf30641028211182a49b461647cb82f205ec132890927be12d489e8cdd040a3eca0e1c4db02f205ec9f2826512124f7c25a8421227a337469d80251f66178403385950386110c3c084610f954f9633c8c26a7c7467404253e183b606dc2c9802492170f94205490982f205ec484890b00494f7e9ef84b5096230829efcc27096e34729edd3db040a086c5ee53db9962083c5ec5329a65208741088cb0a65333041028ce4a6430e6c1d6827d02f205ec9908025186206dc663826102ea223c994890901662152994c571099d4c861cd83ad04fa244c6188571084213446949321198e098448584b31ac54c8667484231a8e17842108d29006a164c0ed82032642361c11e8bf90206119c8d85321840633a42118d4700ce17842108d2908ca4c8403385e102f605dc3c992ef03ce4ca462a49138ae205e40bd81b9004a1084211859309a2244c6188d291a8e00d49ed8cc703b6080c117823117f2361c081847327bb17548d853db82ea09849ed49138ae2108426893d50ae2108426882631216244c61084b1184d244e13185b50b26108c21085ef073600cc25b8d190cee349431789130e1e46049a08203046e11845f2805b24814f562c9817527aa09949edc90b27b322449ebc0b310b14f5660a81db046219dc61648fb82f205ec47d88f900494f4e1318c14832b04f40ca47ff87ae1ffa75fc5f500f63afa0ecc30f03b14f4605c8186a79f171c2e28514a79b1e9c3dc53cb8dee4f2630f8572a78f052c0a88024a78b13d42a78516a78707d412253c18842109426546a38d3a1a8c2d453bfa292132a9dec0c9031d4eee1e280b1030d40968128e2b08ce41129dcc46308e238129dbc47108de39129dad02f1c3a11d481e4f9387ba1c2a153cdf11f76085c7c942a3854e0e8415153b380ea117a9d8c36d06c62dca9d7c1ed25c34b8415053ad8d6a2e429d5c3f705414ea627e811aa74f0f4488853a5a54e21041a753a38cae4e861f9857f0e314e7e25480a4a6c704749b1539d8e564442909c59924254e6e2ba87008f631bac35a82d70f621c5a8c8c68923214e66359917ba2f6430a38dc6e326321c5a0cdc71b216e066a893c0db224d4e5e32b8714a72b07b4150455987ba444217cc5750ab1097e1c8825f05f14e4e1c682faa477171491d53918c4a1c3a9bbc57b26ed4e3e1f38716a71b42a4295537d87b61c9c20091110e421c8c31c937ca717072418953898cae1c629c3c2dd062d4e162bf927ea7071ecc25c538187d615f40a386b903360cb49bfc7a70ef54df62f58734a6f70b8c27c811a90571d0c415537990661bfa9bbc6b30e2d4dd613b85c903b94dce1e485790c4a1c029b8c1c906294d9627a8544a6c71a3c18b53618d6a2e6a9acc11d06314d5603980249de31644778534b87e20fcc554534987e61c5c9a3d0b703314d0e0908184a67f165c304532b86364c9e1d38278a64b0e8413c531da1de1bfa98dc6e326331cf442252eb8a0615ca96bc6bd0e2d4a2e0a0832ca4ff0fb435a8716a17f1ebc25c50af89761f943b850a98ff2211a3d9c7b3107541f641b873d0dcd41763b68762a07f171c80ac2771fdb09543224fc38a3214547a0c04d25613c9e2e286a91de3167c3224df7826a1aac1a84ddd83da0a7a6ebcef11bba019c0328dd69bbb3bc46fb80631bb93bc602b805900b63d02752c5bb2621391e10c93109b4b1224945482f8b7e46023acc071217d044e41790a90eb2391c6d28da309b2044c017802b207e47947934113822642a441784db20ba1d64723907d08d642bc93f92ea822742a441784db20ba1d64723907d08d6136485792d71de249fc6d28da30e921d1c89791772356112c7f68585037201cc11882351f864054988802d038a3a94177809b1e4e011486b857302260092975c10901094b9e038810f227949ee2f081e6a4834c440819196a42f16140f350afa152)))) (q (q (ReplayFast.packedGroup 6 0x32c47529335a20e4cd2a0fc02900b202143a48747225e1ef49078ccb1d4a34b2a0ece6f0bce000c24092329cdf04dc1d68179073605ec6168bf51abe3394081820f1cde349489e82771982091413089c69cdf19cc6c58059041e040c01484b308e202143a48747221e1ef42178585103239baa0dc26113b550660b48d06a28300a410d9140a82f05e40ba804b26ad50561128d06a8274f5464e5215983233b466c921518855046014802f1841503ea0782bb05622782a07d40f13b5447688e8646a81f0b1c4f8540d8436089465a533f8b7a4cfc324516ba2d602faa05c80b03cd502669f84671a41501e016802918294ff610d8ea49cdf136c628428188c20a042338faf1a850a062308faf1a4904de00193fd0c320a0423083ad02f20e6c1d4856d02f6501421085c7227a09dc09b8bd117b22fb41308033043a4dbc23481070f0a2fa45f887510bda136c9768bd30a6e4f6442a84ad0b52193434d868c826f0e6c1d6817b02f20a04a02913d04ee4ff42308177045211d423693ff1ab6309c7378fb31a7606bc130936f09b64bb43c08c4b0a72215c4d9809700aa04dc64b5405a80a11cc23a8d1ca80b2fb42378be4a7fb0a049fe84751b3d500e0b18c6ea7d302e44ed536b8ce2352a918c4ad24610a061408d6b8cf6309a140d3f727fe08a40bc817b00520a0489e8d6b0cf634ec68e805b26d535ae2b8817b02f20a0489e84cd000617249fb802927fe08a4a0086190c8a500c9f48749221e19ec68e8d71241a1c146b554038cf6356aa00c67b1b3f19c46b34281a7ee4ffc6cf8281247e500ca004281845217e42b8856d1f52427c338805900aa015c6a58cd91892324c0f5828106760922a00c229213e19c402a8d7d09b6313a9f4c0292572021402b93e92801500e114909f0ce2015402b93e91946500626d8c3ea7ff04240818c269b3f00a46cf53fd8ce22ff29fdc57109b9485604b80f924294fe610e936ea7ef19ec5f653f598121c1432353f3809a193a9f8c1e7057a02129f7c05b08994fb630c919ea7d305e40bb853902b1476e0bc817b0b4a476a9f3c7050a2949960bc817b24c9487e2b888fb8bc6179c26e4891810a4c8c3a444d18f261f4422741c78916183a0e1c5cd0a35047e0e388910f11000e0e1839b075a09f42b88003186223ec2688d29023e2fe4020921f1ac64f9608384b313c9366e4f18a5b01662cc20ecc0db1d89047e001839b075a09f40e188fb1a5230c4013810327ce331c025811f1b0e07649f28d4709b619c46cd53e588e6367e11493dc83b3000c1cd83ad04fa070c47d8d29004e30c49f38cc70096047c6c384730452315495c8749221e32fc6b1411f9a524f9c66381d927ca047a0ecc5c30406083c9288ce8823f34a49f38cc70b8631e49f487490e8e443c3de9177241a367c9f7811f1a8e46ac674823103b24fb208fc5c30bce047c242914b0c1e044c118823b19d246bc68553ef80b6016402b8d4719d232842f3823126da4fb60b48d0aa7d3040c0b180851af2328402d91f31a8d4f9e10d8ea50f121f1c9f293351ac54f962388d6291f730c4013804f0086013490f8cc717f231e410d810311f635e40b18ca127ca361c40187810f7a05e40bb816923e20564685831f0a720cec6a3922319d14f960138163194247cc6a3805b010a11ac6b148fb84361d2489791730b72367c2868d788007070c47d80030ada4f7e021803f0a2d000e00188fb17e14f6604b80f9017d4f5e2b893d891f70e6c1d6827d03864f5c00188fb04ca15c49ef93d9899e2fb425a93d8a7bf23ec2b8804309a24f94021826527be4f6468e53e58ae2010c268803f04ca16cc25b889718de4f6608389e4912f010493a8ae3112e12444f2932901f2041c0f58c4aa4eb05d452e803f00820e6c1d4817702422c7c93a8312912f225c598804102ea29740138ae3024210cc3e4873b0c06071c6604897808600fc9ec85e323f205d452e803f00820e6c1d4823f0626225a47dc57107360ea45e88043008200fc268921f0cee30b42f193d927be047c24891f9047e30741898371163d047e2b6851680074f94001810304ca4f5c0e1839b075a09f42b884cf023e4f9c25a93df1abe34ec02782291f6606bc9b7878109b6312c02a88fa98c711d426d8d42839f10f4598411f8ae2133c001826500fa070c1cd83ad04fa11140e7811f08d62cc421e8496839f12d408fc6771abd000e13293d70386009c1cd83ad04fa15c40ba83a9039e06fc0d785b504364c443c08c63099e000c20d805b2482119c2358d1d1ad6013418d8c6f05ea295458f80ad023e1cba001c571099e086c2da93110f0a1d443c081af02060994013839b075a09f400188fb804e05d44f2899d10ae12d49ef80ad009a1cbc08f8c6e8007000c02a80bf096a23ea631c21b0b6a4c443c287510bc6040c13280270b7e318c05f8003253e49029f3c10304ca0e6c1d6827d0ae2133c4f250959a7e11ac6ad4c63a7be12d42868d5a91f7312c26d8d3a839f09940e1839b075a09f42b8817902f623ec84a913d0096073c11d84d118c612dc67b816918cd318e58f93e706e2318a9f3c175024229729ecc56d0a3546568ca8084a12b19e47d948fba7ae178c0818265212a0e6c1d6827d0ae2133c47d8fb2a7af19b433c8d66a7ab0cec8f853d398d605a467d532182f205dc0b48163196a) (ReplayFast.packedGroup 6 0x5e41cd83a302f60a7c625828710be216c012804104ee506c7d941cf888a4fea09bc1cf17da148c69d805b183a4ffc61381371cde15c426e84df121e317c66e81eb15e2080c65e8fb2921f148c09b8e6f00060a06230842c839f000c09b85231cde16f42b883ad02f20e6c0bd81cf095a243c9ff8c1d09ba137c9468277227a0a04578892909663464630ccd518bf083c9174929984630642f08928983b05e40bd9407227a5042494d1b1041e086c1128c19182a3074856914f1251243e0e784ad026e148c73780030ae20eb40bc839b02f62f442598be5227a09dc8a841cf800604dc2918e6f0b7a15c40bc817b039e2f445f4890f17b244f42668be5006a118c9fd86190c8a137c6048705180216dc21787c122ee46ac5ee8af1846207aa487c5230ae213741cd83ad037e09dc00181370a4639bc2de85710bc64a348b28608885b16f47d741cf800604dc2918e6f0b7a073c230846b085a3ebc6a5442d8ae2194426e41cfa7fe000c09b85231cde16f40e78c23085a080c1079251183110b602d817902f610b460a913d28223084484c0850e92443c924842e885b016c00185bd075a0e6c0df802d04ee02143a48747221e45dc99d8c210ce630d49469335235630620e7c1370a4639bc0018571075a0e6c014842d037e086c6c08277039e133468c928d266634b20e7ccb5085a0e6c1d681bf04ee243c0e78908921f10841cd83ad037e09dc9ff8003026e148c73785bd02f205ec22080250372168c323890f043600a466c8d5700b21c1492085b91a9d243e10d802900b632f2216ccb5026e148c73780030ae20eb40bc839b0ada05ec21682771f522bc410193db281a06e48a79237190e152c6668525121e2ce4990802518be45d2578c05b00524ffc2de9333010a332c3a3928d22ee4d7a216ccb500524ffc09b85231cde15c40bc817b227a13342168d1915e2080c1188cd900b22242578c17b02f206dc0ba8c6115c6293447680250096074c635812115e13186107822519f63362216c02927fe04dc2918e6f0006016c21687d30e9a0214101857121a21372216c05b02f605e489e8cb500524ffc09b85231cde000c2168225010a1d248878c6104623342630c571099a274a216c05b02f605e489e8029221a10b463087c519a346ac22592ff19a93186856805b0f921d34042820f19a205e40bb8c6102c63224670927302b233c428f85dd27dd334688687c58b7a4942216c05b005245041078cd1085a1f143a893d9188a07ac3398d0e885b05ec0bc913d085a33da8a0c17b02f244f44488cf6a21b08c411d91ab19a132d600181370a4639bc130910d0e8e45dc8a093230ae215b47d48cb500b64d7411a914f246e321c4048ccca28344343a391770e92098412e8029000604dc2918e6f0b7a08948a093332646332c946935fa2ea4cd49aed1ab19614cd621085e302f205ec0dc802508721822991c25d0ae205e40bd913d099a454694684dca28309840bc817b197244f49918d18a21b098412e81370a4639bc886805b00b2015c66c8cb9192608c49f0914f00964f4a886c02927fe0b0c0424cfb99f6453c8568c9302c631aa63ecccb1a1e42b463e4e6f8ae205e40bd8177185a2fd46af8d4300524ffc235805b221a39bc1308cc1036e44f426684971a4a25b4012804b18ea4c8c3a48085041e08940b18ce52826341a737cc2d17ea357c6a193ff221a11ac2b8817902ea05ec7378cc1036e44f4266849714fa2cc44b680250096074c63a812116fd39be02d846b005239ba886c05b08d600a40bc817b0966349489e8cc11cdf086c65ed2492481148e09b8523197a2fd4737817b02f2108c0dc8025009a31d40b18c9d26ba35d2737c137197a357c5fa8c2d02f605e42118523037200940138d251b0233040258c751cde058c64e4e6f82f605e421181b9004a009c6168d5f1b0233040258c7526be50626c0c471266a4ff265ec52300060eb41cd85bd197a1864868823104ee192491c9174997b000c2de85230ae239bc2668cbd046a443498f923717e24ffc6ad8d810ce634b26c0c56d0a8e0e8c3928c2b1b0212cc51486b3145932f600185bd0a4617d494f8cbd090a356c65e84850ce635f265ed41d0a46454473783ad073609dca1191f3185632f48a08d20a8474ffc4f194231827304c0b38c1ca8470984a1153498afe4d22a11ccb502ce321a737c0031cde148aa10c3a30752452c8f983509cdf12042de85f50c11148e73785e7084615c40bc856d02f6148ca1181b7227a0094266804b2842121428b5423800639bc29186190b7a15c41d6839b04ee48e4a0fc4cd0c91148e291941d97da19cc5fe4523800639bc2de85230406083c98f8ce08a474ffc73780030b7a108c2b883ad02f20e6c0bd852318320164a11941d099a504404287470f7a483ca0f8c34a84f02148ce920ea847148c6138e6f08e23084615850f23e624a2291c5231cde179ca118002a84b19cc68e542388c248caa10c0030b7a0eb40bc839b02f61864324860d04ee072c0db80248a474ffc73780030b7a108c2b883ad02f20e6c0bd941d099a148ca0fc6190c9209dc0db802503964342291c029084605e40bd941f036e0094025942100b202143a48747221e1ef49078d671a5a148c63e5421a83e05ec0bc8423036e00940258c6102c632248f98ce0a83f00a4a0f8cdd19aa)) (q (ReplayFast.packedGroup 6 0x359c9078cdc98cf15e41e48700981b051c35e8ca897a742ec20541fd80f607f25e8c17515e305dc0d64a55841e08a467248e980de137a46fc57109c122d62bf9385216e458244bc46b26650a0665081671a1507661cd83ad03b209f45e88bf904ca4f5a0ecd41d0a46076410190d083b3186429185e30b7a00d40ec8bd300e22f5c0398bdd00ea2fa400c801b075a0e6c14090d1047609dc323860908c2203c60288970e690a060388bd700e62f7403a8be917c20c841409182912f1c7407886668a474fdc5fa41d997a204dc01a8053012e07645f4807b17ba148c8b68bf48a4707645f48523112e16f498f8bf0912f148c01a81d917d201ec5ee82870746036c1d6829f17a2002c1cd827d17f249b413293db15bd148e01a81d917d201ec5ee82870746036c1d6829f17a204dc1cd852304fa2fe413289da8a4707645f4803508aa148c2de81d925522fa2291c203006a07645f4807b17ba2f4404b813700a62fd42eb91fc83b311140ec4137826e148c9ff8bd08eb705e40ba802b280e4d5c6074523826e041c0818bec826f00d40348137181a041c625413781f2040461340ab807616ec6358ea4811f34846ba84651a7d00d609b8003011e1d6c01a80ab1abe08dc86840ab826e023c0dc8c87006a347400181790ada05ec2fc80ab0a46172402081dd004a108c69d8465112e089c67f8095061a146a44bc42302f205dc45a88e90926153c0ac88f1027a325a291c035011e1d6c05581370372321c00186190ae213341d6839b0ada09dc2918fb3043a237c01f86490b8a146a055c137011e06e46438035184e000c3ad86190ae213341d68179073605ec119822f04ee148c05580250b261922055cfb319fe0e6c0ba83a9007e31bc189927505de295405989dc806b15c409b808f0372321c26683ad02f20e6c0ba83a902f62bc40838897040608dc119822f04ee00d42118025007e02241898d0f196a11bc0558c67133a04844ee4cb59a4a330413093e4806b19ec6928cc11a8612cc01a82610b7645cc2318c6ba20e10ba44bc67b0006023c2b881370372321c266875b21a207ac57883ad02f20e6c0bd8d2509663b142118025008200fc13b8cc118ea09842dd88971ae92bc63ad800315e219ec8688c2c9843108c26f4af1826e023c11b8c6a8eb71d6c5788c2d182b19c461a4af1826e023c0dc8c870eb62bc41178c2107360eb413b8571099a1374083822f0372321c0bc817502f6108c01280891a1e32d49f2846f18292bc63ad8af11843359c3388d5e95e304dc04781b90ae205e40bd8af100823082578c137011e1d6c57885710372321c26683ad073609dc63593e5196b50946964c21804a306621184dc95e3097460c8af10a45306602093e0982b09846604af198d609847de475b8ae204dc04782371cd21372291cc2704c23eca055caf11841023e1d683a302f605dc055808f054203d2047c0ab182a023c42c8cb50cf6350a055c39b075a148c13b808f026e000c60c80ab12261d6c492826112524fe43c487c7197a32fc9f54cbd820e2154643492998a20a1c672492599620a1c620475b8ae24a348ba923909bd02ae0478c19020e0e8c1d6829f182a0e6c291827702ea24a447c889304c202e40558cb919623104492805f22ea038c3ad8793247232c499492ef198124a60478c19020e0e8c1d6829f0736148c13b8137000615c464384cd125232f44ed8261196e11bc6604cbd8ae23072643c17902f6108402180249253023c60c8107075a30541cd852304ee04dc001857102f205d40bd84cd1252009467d9329183b4a342704c19875a30541cd852304ee023c09b80030ae205e40bd8c230846138460c8025008613346434c19811e0e8c1d6829f18323034080828710b5305660e844507360eb42918277011e04dc0018571182a4fec65a8cd1099a32f423484631a4932f6994810702ea32f467dccfb1a1f28844d380b913c533ee0448cf19336274c05c89c6997b041c0bc817b19793346083817902f6010c65ec025197a098442a4cbd8cf6330265ac00307360eb42918277026e16f490f928d22ea123c3044c15888a15c460c8c15040a32d48ba867b185a123c21684dc996b05e40bd8cb51842171c02180250b46192265ac463052a30d4643d28d18d719ec6164c1d8b420e6c1d6852304ee000c2c985710842507a578c261196d148e09b857102f205ec0db8041004a108c26f808f02f605e489e8571099a06dc09b8041004a24a400185231842306423185e100ce05ec020817701ea0a0c22587d30f2a466c0f3452382f605e40db8041004a108c89e85710a46137433d8d25047a4342494c42318463464291c107096621da047c08f1a76309c42c8c4b01f2148a42cc3ad074605ec0bb80f509b60a82047ccdd184e04dc2b8817b02ee111403385e110b203e462580f509ba198c141808f1f6608140f3878f0f2644bc3e8936f262246ac6af85ab253d023e2f0806702f205ec89e80411a3a466c0f387930fa246ac2308465011e08f46af48df82f205ec46e88df0049243e13b864890b3337409b817902f605dc29180f5050621640db913d00823474012919b0bc2019c0f388530f2608f43e88d5f08ca46aa42cc5e100ce309c09b83ad02f20e6c0bd82771f660984102885510b2079c012878f008644bc7528d1c8a4733746138137075a) (q (ReplayFast.packedGroup 6 0x19ec52a8c271b3e136c616c0fd1895309e1868a550b5e19ec9b38085184e136c6cf4c2780aa312a52ac0df14aa30b4013802f0cf6309c0014c2d861a000c0ba817b185a19ec06880cf1a52097413987c918c63eca694c4ad19a23052685c0531a5130b6001830d001630b468584ad1a8e443c668867b182930b6023800b061a15c42b6825d1a8e44bc4018fa9185a04247d94d479a521d243e6808502124adc69d4d2982f605dc02d805900aa3364624829b01e9342e0ba80d498c71cec4014a5594aa04246cf4a5581be29549b58c2d861a4f72615c25d01ad309e8dc8c158992347252ac003004e00bc016867114a923ee2b881750ada05ec7d488fb1a3129560ba817b1a5a332c47dc4c904e6035a3adc0272361037e01a8a5500e6309c3ad830d006a29540398c2701be23ec6158c2d00523052616c03500a604dc18680850e8e1ef43e78289006a014c18685d7026e02143a387bd03d20c7c8bb83a300e2352c6518d7d101e11346d4851f0da216043914c2b806a014c09b8c2d19ca362c0149426984f00d452a807301be04dc6318c271a8630b4672802918bd309e06f8a5518c600d40298137061a309c3c9874b010a5044014802b181f303c2878c2a984f0c3406f8a5518c604dc61385d5236200a46b54c27861a037c52a8c63184e000c01a807100e6336464991ed1aa617ac4948d56984f00d40398283184e350c33d8d3a984f00d40298137184e30b467280290bc24c5a613c03500a604dc33d8c2719ba00a49f187ce98c7318c6af846d1a7533ee67489290e6933a61d183a90ada1a34382872099a316bc2174c878bc2206252ac0df1d8924a630c91b291f723ec236846b1abd23ee6a184751a75037e09b803500fa0c341d683a300f601d414f80df234209144e482b1138d1d6e672867119d9037e03e803500f623ec1238079026e037c03e875b08ea501464b8d5b0a1e500a3adcc9d282e334206fc07500f201ec029830d0eb630b464e8c5119ca24a406f475b861a002c029807b00f201d433d85879896325c6138cdd0eb600a404b85868eb7021495c875a91f700d403a807b026e0c3447d892914aa11544e84a5588ea33741438c4a91f70e8c01a8075075a01ec14f813713910c36001820311f6321c52a8ce903b600d403d820311f6321c67481db006a2954039830c99d308a410d8cc0861b321c2b8830d09c9321e47d8c87040607645fa81db043a2f62186c8fb040629542f78cc726da08a410d8c9d198217240ed8035001607741868cd182c631d2663c229282923ee2b888fb248d32fe2f184dc83b7011c0ed4cbd80f2150a65ac6c906ad076e2e4827303b5321e6438ca1807a002c01a4c87a33631e62b888e898ab15c401a88e980d223a206fc0292572025c06f8746986346740f240038006358a5fcc80b22e52ba61d6839b02ea05ec06880d5008e09e254ad33b095a03523e1c7c326751cbe0bc817b037201ec01241438b7600ec8cb91728007050c0018c31075a0e6c140c279028b15c40ba817b01aa033c02484ca8287000c618857102f205ec0238145152a15c426f806917f2050c1408ce9152a351c3978109041e4cb40298085005631e42878d788287000c61880470ae2050a54ac0530e5e0a04674806f00ea01e45fc8c55194203fc54a8d29005e0a1c107867b010a361c3a385c30bce1ef40f283211a1608ec3054a9580f201d462a806f17f21cbc1408ce9075a0e8c54a829f050e083c574847f1af12a563978281152a19ec6c34a959942315467483ad07460ea4240823b053e342c1a6828706422d2a397cc8717f211c43978d291af232842878a94990f321c0018c31008e0e6c1d4806f1a8e11a42318d871a5235e411e85c30a1e14340ee91eb062d321e0018c31008e06dc0bc817b227a00942118d2908c6351a140c571050201cc65a4a9582c631e2140c003186205ec023857102f2051689e8143899646e2001c0a7028631546438cfb197a2fe41078cc7197a2fe4082814318aa029c65f8d87000600a402c80850e8e45dc3de8749036215c405384cf02ea05dc03a80711a8e3284140841b0bc2488c226823b028e051454a8a35015a1cca65fccbd17f204140148059010a1d1c8bb87bd0e92443c663814318aa05e40bd85d7197e07a4694913d00ea01c46a392031941331e65e8bf9198e33446c384750446353c6748059213d353e0a18c55014e01cc0014cd1828631540538cd119f733a4039803499a3331c6688d29190e0eb4053839b04fe32f45fc820919f5321e65e8bf9014e321a67dccbd17f2016401481050ae2029c2678175010a1d1c8bb8d0f090246ac6a34cd1997a2fe40148d80997b050c62a80a700d2000a526ca4d19e1050e0a18bf901b615c405384df00de000a0a1c0db0ae2029c0a18035196b01ec26f414399d2083c0538143190f15c4267846b08ea11c46a38d871a521704982800b0005050e04b80fb00aa33a40a18ca100524ae42c3c747050e037a0a1cce9005201540a1872f25721d243a3910f22ee46ac6a38c870f7a07a418f8586990f16142eb85df1b0e368c95384811df634a2397c46b08ea351c6c391f31af1161e3a3917702f205dc8d58d4700f2055a0a1c20f19d1037e0d8929b0f7a079c0f280df0b0e050c3974ae3850e27d2526cae301622932637c57f0331318e2358c6298d7) (ReplayFast.packedGroup 6 0xc3400181d9219e037a439c03b0b7645ca2d2c30d004e000c01a90cf0b4a00f406f45a5800616f49328608839f01a427240df97d22fb45fe8be517ba118c14a40278006037c0138461085a073c9fd458780ea21620e7c02708c2000c06f80d78bce48ca013c57110e6137443981cf0006037c2c380d70f8632e42f481b9004e16f418686191122346421084c90b52169432248919a76042468588de81af073c4398d3b0212161c0138003061a05d40bd8cd900b2244c0df827311f6035c01784ad1121244e43981cf19b2016469d81090b0e009c001830d1972237c52a8d1891bf00b40428749221e05d40bd814318924cea439c02708461cbc48988590846009c397887300b2015462148738746108c013872f075a0a7c616817b02f2244c01281b723b6161c06f800324be0c3446f8873188e335465b8287005a247c04284510e8e34dc3de92bb1cee177c6994873836e037c001925f0846009c397830d005e02143a48747221e1ef44398ae3095a4cec2178925242d2b8e186802708461cbc06f800324be06dc439802f010a1d1c3de85e70b7a05d40bd80d704ba18240a18451124a079c0f285df063e1b4c666487382ea05ec65888731892050a489c0df0006179c2de84550c11237e61688df0ce63474635802f27c5237e0ba817b199634b40168143010a09743a480d7221e4cf2439ccb119aa00b48ca933a8b0f073c013800301be0c342b88035026e161c60788df00ea21cc8d08c1c91bf0c3401381cf006a04dc2c38c0f00a6006400d800301be16f46118029010a1d1c3de8ec500e633649078d4b0c32178c32289130b5121ce1868027039e00d409b8587181e014c00d800301be16f41d683a30e5e01e403a9305053e5044042874911be304c1d483a3069a05dc5718cd51912310c20c84b3012e21cc4df92e9141d2b8e60a8167191e2b8c61f48df800608ec86888de982b33dc6228ae389662b8a2c3c053003634ec397807900ea325c2c3816719fd303e8ba80df182a48e40e780df000610b46074c15a2ea00d40298137039e037c18680030902308c01480850e8e1ef460785e31d8a01cc0388cd91926355c63192251aa5303e3398d4a839f073c014802b182a303ca084c158006009c0e7802d005e305452a8cb6982b000c013890982ea05ec2c4c273019d073e2c481ce8f8708c40ed45898b12111400180df0b7a0c3430c8c350c8a191c25684c904ba09cc48491e918ae31640848cdd0f86305262cc05b0286318262bc17b02ee0a6c03980f4985b0424616490980b63ecc65b8109121130d60138589000605d40bd80d10c86033a399c01b235916962f186190b4a169c48991da8b13111400180df0b7a00d400d80190b1218642f185a90e66244e62b8619073633a438e87348e6700d400180df088a341c2c48ec500e616f430c81370c8a317c8ba848b19c1162602d830d026e02143a387bd0e9200d420d80df0ae215b4676891300ee46c42c285890bb230d462c8ca32482025c399810d02ce31f2683c00301be10b402d830d026e02143a387bd0b7a33b44898cfb8bd21822489c445242a244c93d4ced826e00d40398c5f236217646764c578ae2315c3334c75885e441c8b94c638ae224a462bc0f109bd31262568c2a96e7136c14f4a95850605fa013cb7327f6037c01385e916e6002c01a80030ae231d414d84de804f31245b9800b006a011c0248027061a05d466a8cb119b2016c2338cdd021202140a1874904ba443c54a4c49801600d40248b7318ae502400180df0b7a01f41868c49092a3eba62bc05916e6002c01a80270006037c1868d071892178c63a828318ae05fc6a98d3b0bbe042498b417f8bc205fa62bc003061a2dcc06f8d071892178c00885bd00261864005803518c60e6c2c0873498930784013800b19f634a4624829518ad34a602c80fd010a1d1c3de9177241e46ac6a54d07801600d40248d0708ce11c469d4d079a3211ac68e4cfb875a0e8c15087ca98eb004400985bd073618642d4866719f6318e32280cb0c8d2dce00180df246a2dca625c5bb26192dce2b6800b006a0124022851690370bbc1928b728eb708d498f40df80fa000c06f875b08c2433ca02875b01be000c23090cf1a4a11c46af475b861a206c63a8ce51a0e350c6258c630bc21d6a625c81b18ea339402c80df18963494017807d061a000c6318d29010a33043a485c903b609cc0ef910f048e0c3c9068d8e9a0f206c63a8ce500b2037c6258d25005e0c34001817502f6341c005807518c634a4628808519821d243a38273221e1ef406b8e77095a4bfa683c4231036037c0bc817b1a0e33046a3c1b7008e0092683c0df18ea206c672830d00b2312c692802f18c602143a4910f26a531d640d80df02ee353c211872f008a31d463181691a8e341c02b94129a8f206c06f8c4b1a4a353c211872f008e33042dd8d469a9f312c692802f061a000c0ba817b1a86016c6a78cc104e6011c06b8c63095a24226a7cc4b1a4a318c2dd805b1a8f00bc18693689a53312c69285bb005e0c340ba817b18c602140a1874904ba443c9ad80d698c704246af4c4b8006309e0248a55899246e240dc0df000605d40bd867b1036009c017802d182a035c1398fb2903719ec52a80df184e500440d84230e5e012468e481b99ba016418684db189603f49f1881a984f))))) (q (q (q (ReplayFast.packedGroup 6 0x39de0778e76a20f189437e50d58af21c0284fc2d50f5940361f781989f7b03c495a4fa982f20b7c86540ed8af20f247d1818481cf03b40734cd581ba0fbc66a4fa3a1ea430a095c43527890496092812b00493e861f2837517a624927c6c3d523993cce30c82789df70f4c1d3830304ed39de07480249cdf10043924e6d828205aa734c3a707320eb46a94ddd874e0e6418a40e781ce00926d4c2e10d19368e202911a9b3f0f4c097818f04e60c626c7c2df0049362e1e990cb21d20b842d44d87886a328c28a4853878e15e44298c8e9b03076c18d4d798d1e0c6a6b5c76502d933a63638ce89acf15a426e4d638542353c15241458ae205142674d5f8092126a6a9d0e91f1a0eca6a7c0732489352e20291189a8f0b841d94d4381ba066269dc5910b1a1b4a63acc75063534ce1d990e904aa16a260cc425183134b65e991609a53435c8da4d258d0e16a268cc0690eb5342e12883d3004e435413b4d07886a132a67fc1c918d533ee203872499ef04bc0c74ced8cc216a2674c6c10b51339627b851499c309542514cdd87c2437a66cc743081533562be8198999b0f64066827c99970d8c2054cc187fe0eca65cc147196f15f40cb4cb187a60724484831a994715a42654ca187a604bc64bc0cd031d324e317939a991f15e49dd4c89886a147263ec7e70af243d49dd4c7985ba315263ac3a704fd039616e80e498d7094413c4c6388a2152212fc3bf04bd31861f8938897b312845ec428b8b720a2a62cc05b266d06562be8194838f17040e34c5787824d0a62ac3d326e1314603892928523016414846ef80763e8a376c05f1ced185e37786168cff1bb433f424f8366093a60ec3c5183930162bf8c0497db0fb45f648df8792237a494c5eb12513126033927a988f01ac8ec40bd8a7602f2622c21125dd20260328808988746a436c86dd20191cee2e4873a82230c1c088472f88461cba620c04f1cd930fe1e8939c986b123c7d0484180f62102616c04f23cd309e1f990b9107e15fc60281970d5604d42a34c23880a19840f890f8983b15dc9e84c158aee102c86e93d0982744cc8678276981f04b40c74c0587e61c5a600c3c90af21db4419818526c6430a5fec1ed23b92fb62bd92d697d3100439047ed8aee1fb25f2c40301e6068a5eec5f10a7a117a5ecd2f709992f5616f88fa95c7054c79c4a95a2b2065a492c57d027a065a48fc3fd1bb9244e203872092130e9c1cb81c904f123ee15082a501364d5246fc579030d224653a80b31755217e09d819290b3061c429c775107a1c02416c54d0b051f3e3e784e09037190c88847ed8166061a3e7d1cb00ea13723e1c1c904911d6e20381a28e77011c13981de8d0b13142b943318b8a4fb2197c331071a0cba088c1110d09169602c87ce8b1301b411b882c8a47128489d442d80d644fa186c17902f6351a145c2f50389037e21a849a811f00ec9794027804e037c0478bf083b334fc69084631ab5023e650830d000605e40ba817b03b2118421680352372033c48484ad0992097414581b9004a108c0478a95046e148c429428b994205ec0ba842d006a033c12e800323721324256890903b2118418681770516472c42c82830e76073c3f6428b885a00d465080031212076423091b9099205ec0ba80cf04ba12b418683ad02f20e8c14f85230516249442d885f00490a2e18681d908c2000c650842d006a46e425684c902f605d4067825d0516073c24488911a49148e47d81cf11bd10b60ec84611942037c18680030ada01bc036808700d201ac2a2842d026e46e448484c905160182216c3a3075a0a7c0bb89c91362275409e8c89050e30fa145c17b02ea033c12e91b9095a0c340e7891e83b3328463c808c811f46e4001817b02ea033c12e84ad1212037c186808f1226330469281cf8b76169206fc1cf01be01bc243828a839f037c01381cf090a148a0e7c1cf004e076400190cf01be035ca028bf4839f009c0ec80df0846000c1cd83a9039e2fd42de91f317ae10b403a914b10b23014397875b0f8601145f0942117b22f54189881a885b15c421684e0839f009c9fb40df839e009c9fb80df004e2fd40e7c1cf0ae22954145d2790069073e06f830d0ae211840e7848d194216246a1828b19ca137c54ac57118ae1372145cae302f605dc033828b18a22a5407a4ae380da01a4672828b18a11626571800302ea05ec2c48c5495c73154230830d1225295603484de923f346466a828b188d244e0ba817b01a212b4067825d112216bc2d2923e912319ec68e47ed9a3205fc66a473b8ae215b47d48cb102ff019c0bf45a5807631d20e7c0df004e000c0ec8c27092d037e01381cf0922122c5f28be908c2000c2de830d0b4a2f7406f86190bc61cec305823b17b200ec45087810f8221cc918933a8e77178c0018619004e12442458be503b21184186817502f61cec3f68273008e033a39dc1d90b7a182c120827327e9169601381cf0922122c5f281d908c2000c2de830d0ae21f0c39d85a50fda13743408c090a9e4aea3f6cbe117b200ec2dd8c011e664ce22d2c0030b7a169439dc5e924591696248802709162f9400181d90f862f64230830d17c216943f687c90e76312c2888bd48b4b2f8460286db1801073e00185bd19f6000c21685710b4a073c44848fb9a3a040462348df9f6604046204891804e) (ReplayFast.packedGroup 6 0x4612a4ec04122e1526e8f6877b0f4e1ad49065499849a0efc1c9520d85ae0d74906544da89a0beaa4bc4a70c914dc61f99370a92b0d7417d5141818e063a5fec3fd03da0fcc2bf8bfd22820d3aa35c36d28d5206e1ed881aa79b50ec9e6832ea903072ca40549387b60ecaa48c2770c32523e2e48644a91b1004a4286590e49522620386f302ee43a4a449110a9171994a3e54898c724cd2a43c62504f5440e8818c56a90b16a4674865f0e49520e0228132a903032c13b435b86b650ea879c3f7079a43caa3fc1ed07fa48c2a3ec1ed07fa43e29ffc3e727fd51ee27f868ca8ef51dc08381091b8151e677380fd1c6951de74c81031c6951d637a82e7076551ce00e800f01a151c600e80d0a24f42e441f9126a8df0f24a1a546d876e518aa35d0df21c151a61e18c92a8cf0dac9a18c56a8cb06dc0dc8242a38700f406850c98282470a176c8310ed60f0486482ed2185518e1f3946186da102aa2fc7b5107e4ddaa2ed0b9107e31bc9d080db0ca20aa2a2dc6810d9d473620091cca8b30fd4a2bc37d082d1a4e34986970b1551562f385a8a8a707b47c554518cca0a82970c3fd03da0df4a28877d108e30149d086ab0ca24b82a28c37d07e615fc637819701b604d4a28891e83c30fac3d190b90652064c0f080db053d51461d38bfca72f4e5c3b7544f89f213dc17451c387da1af48e18beca89b1d9c3d0511d8b8a4472a25c775107a1efaa24c1f7053d511e1a0829ea88b194431a54438b8607726a5c6651a9543ce12890f310861de489354418b8609eaa1fc57928524382127c753049d50f62bc8c56a87313d4a1c543b87c2102a879c3c90af21db441990f2a24f0fcc89354398d56151aa1bc03f026550d699090f5192532e61f58cb8a867163435450f391be43cc38053e388064f8aa18c11505d150be3b681849d53013c754537f828e15f4196937f032d50b62df86a8a8570fdc20b542990761d0462b5427801e005c0454de98af20f246f488dea84b09f413c804725c5508e00f801101a1508610e821b1c15507e0238045062533b673f8e0701ee3b4a32dc65b19d950767718e9101ee38a2a0dc31700960c52a0cc0150016034aa0bc57f07e6065aa0ac3d70d4a1c3a637c3f318dd504e22081310a2d50462ab852a8eaf44bc3ab540d81e6128433284e0a817095c06190eca6b31a3c9ac540988a2479aa03c59f0b2e1b4aa02c4350a2d500e2e28646a80317cc36953ff99b21c629fec257273d4fee0dd81b905414fde253913aa68f4e841f9857f268d489e37b9226a7eb197433185a8a7d713d42a784350a294f962cb8646829f053c0a48024a7c703cc5f293dd00ee0a7a6a3c6f51a8d4f86022804706314f76152829f0bde49129edc1750ab24cd430c80d88d231a4439853d79a320232940d28124fa063a945c6b925154f4e27a851b0a32153c86753d1a152149a9ddc4fd0ae54e763528f8ca7371dec9cbc76502d537de2bf83f3217220fc6fb53918626173418b538987fe0d3a9c2c07902b9330616e8cc0a6e34ddc423877d12494dbe0538625099d4dae0388156813b0274067536986ee01fc0b7536782520c5a9b1c06901154d7e02491e2a6bb4314861535b86ee05b29abc5f10d9d4ae62f986ce9f473e8c6474de98eea4ae2110cdf51bd208846fe53558ad6145a9a9c1051b8549ee2f1927aa68743742054a958afa2a5282ed05d02dd4cf68e5800b237548be93e803d245d34a60a781491a514cee228854483f74e7c331802503f60aa299bc06900da0a7a99ac6f1122603642f59196a56f1ad437151ada64a105a1f4c3e923590bf61e982fd256d4cce1e981d324694cb62f78666a6531c8c390865919d1450635581352281491e2f292470d9d060e0598182a6470304052532187921fb298fc2250452083c7e453178ca24e826b5cd6b0ef54c363599348a60b0f24864513f88a6138a5fac3f30afe44fc9d04be1998e2fd41138be0a5ff062413b52f788ca387a918c3f324614bce26d8548a5df0b741a64d1980d6346225fc4eb097d49060539240a5d332bc0b18c8490b30f242bc8858a5af3e8c46f52b9907a1c0a95bc26b07654ad6418883f17d94aa673b81a2a4bf0f4c92f529389421392946c06b02ad49ee2f28724a4eb1ad49a4527388a21372901c06b240549961d382769be737cc700525f83aa16fc18a52518bca1b3a006c00d01e949262be83f317da051c89f4d4387de350a923c5910c1549063a088dea47f01ac0ae5235807a09da919c071014148c6128829f21f2036c32890b7a16e31ba917c01501a14726124824300da4722916c0f32389350e32b8d43216f42dc9d051ab880a46aa912c6b50e29487e2bd8c60a42f100c8655215818e09da906c13b0659480e03481a2a3fb1aac09a8356a3db15fc8b051e7a51215126f9cdf304163912665c3e1199535e608e8d78a3bb0e9c18d51db877a1bfa8e6c6c90e4946ce9c88026a35b1ad49cb51ab8cc2196c6c551a988a612528d0c5c90635359e6b385448c47129c32c8622a33b114424a519b8ef233528cbd0d70e6945d69558d630be60a828b6c0a704fd45663828318a2a30eec3f6406380c6502a66cccd91091452e22884e297ab0e7c1d38bd4a283301489fd0b7032d37de6028df7032d44f60de8d8ea24f4e848938c6e9b4719946d1510d873e0c4a6a1c57f1a85)) (q (ReplayFast.packedGroup 6 0x1bd40db84210b9e16a2aafc23d045e08e437b856f076215ac0db84232abe558c6ca918525a2173428a5563847a08bc11c84231a121bdc37a83a5075606dc355834f2ac616a42e686db1b21558e6738323075e0e942f682a11b1a0a245a584871aed557e2118ce71a121bdc1d7856f0dea0ec41d283ab036e173c24191850b5236541a785ed06460a846c682891695554eaaf95529a271b64682850d1a25557eaae84230dee15bc37a83b1036e557c8c285a90bda19c436e8daaaabf17242e6955b8cee1b7c6d05553aaa6556c141955f2ac319ec66f555f82fe19ec69e555baab6557633d8d00aab71bdc379955b0bd6199aaadc6dd2ab319ec6b755578dba360aaaac50d1aa1554e33895518cf635a2aa7cd451a4e119c5fb45ad8b5e16b4698554d8bc20814376880b10e554ee1e8953aaa97098c8b94e7184c639c2a23c5cb21794f66319863114554be62f185ef048946ae0328525089d391e97c851a8f230e9ca2347538de646aa08fc5bb023d1d4603592948b0b00cc13093d90ea21d4c2c287891c8d1d4637693d90ea21e42aa4c2ef05e23ca2aa3c31f0f7a488a957c029041e4abaaa2c059041e02128d3c5e1234d550e0369294aa831db49824cd999b24e3aa9fc5690a2954461e59511082d54f67d9908505e240128d6c3cd235954ee395870aa17b153485e4c7587a6072463a518fa79e191437b918ea4534c149148196aa730b5c8644bd585c24fd45ea51558576267a06cc4a102ee1bc48aa80d9122618f431b865f1a4954de359906caa6b197c26e44a38c6e128aa99c63d0d421c3aa98c3f326ed51861db9460aa5f1acc29741838aee060a88dc40322350a2e01b828aaa5b03ac9fe547b85ce51eaa95c3ad004e18941cd827ca7f700b47d948fba7f623ea3d8c3ed0f61042e038810a8f1b019c3c653a580f24e92a94c43d1e5e00929a1c3bb268551d60bc94749dd714e4a8d4ecb9c2a11bc71b4a8d951a3b2c1448eea984310946105527aa2613729a1d343030d3eb67d68312aa4b43d417c552387ca2492a90c07723b142d660088df074e42d28bec3e522f9403606e900c8c1f3e24307551f81fa03e40808db8aa3b15bc2704db58212041c6da551b80f2117aa8cc0150016033aa8bc5f50b513f8e1ba89ce95173f8c54581091b8d54560978a3e95173f8c77142cb859638545458e36a9e753cc71b82111bf55386a70851aaa2715a428c5511873e0e5418a550f803a003c0694adf836e2b7aa86cd611ada1b7c680550b8d6a2a3aa84d3e12375541e2b784dc9ac70e9c16e8d6299ef0f5467b532781a2074c993941e9e5f13e4797416189f205828dbc2e1236d54162399022998305dc6604c15878a3052165c2cb2062119c8284f179c523d9c0b18f1695bf06ec13c4a8b88ca3882165c46d08e6406a15fcadf15160b2c15f4a8b951626c2a81ce291ece059c80055018c4a009aa7fc2b9163553f613182611d2953ee71494f982063a42a7bc5bf0b860c52a7ac1071b7553ce10782291fc153c653d8bb70166287aa77cf4b201e0c9c7e354ed8d723ddaa75c3f507ee444aa74cdb7020e381aa73c73d0dc94c7e6dc8e2d096e384a6fec3d70d461c3a106d31f041a08441138df4841b4c7c6fe820d1c155396a728dfb040a37b2a72c21b041e3e3aa71c5170a321a9c22154dfa9be26ca7c4c1b71f1153868998318a9bf266460e89bea9bb02cc51b54db85ba10041a64f2f85be3cbaa6cc04308854cae899932aa9af1a9c18a42bf93660afc56f51b78d3e46da9b3c13101154cae28b83110a2929362e08514948b293405980b514893e4634f93669a670f4c6994f8983720902758d04320ca11b47144a3f87a64caa110c39f072a0c6a10ac0b5016228fa109c6f305ba3ac2103c207042a084c105822304410856103822b042a0882109cdeb042e3e22103c2131f22081c10f82209f233f241048e0a84273e747c882131bdd53561d38399063514f629e8800a9a7170c98954d180e201cc9774a8b858a2a2aa67c0b314b1531e65c8a0a855b0ab4a6354cd87aa05d46c7d0e91b1e0eca7f1c0fd020238a2546c28d050e3f8a15ad4cd056a0ae41658a8ca99b26d44dd82b313610ad655382b515212b7e5488a9b058226ea156cadf055a276c15f89c895bf0b1415c82cb15bd532e1dc83bd13d153261b48a0aa98f531c4f889e10556273aa63d4c716320b0457342ad855a0acc4e354c7855e0ad4570428f87de05cc14754c589c215cc27b93f4a2ab455438491110e1a0e5432f8722a96f0fbc4925411a8221efaa4cc177296e068a91dcf9324761562a43c70d0e1543561e4876d1066237c86a80a7290d483690682d729321e92a61c13d27362492a60cc6121de324a194c57718ad0a3e85c87a30f5a064c1478328a97f43bc3804d6b827a35aaa2bc3cf28ad52f62de90faa9771734354429385260d0aa5cc37d06fe0ba2006c069001a0232a5bd4ad076552d600b936a84b70074171825aa42b072c90a53db880e05d437983dd21d24f6aa59c461230552c619f8382a95b0d14a5654af807a46ea00bc01d002e03d2692d0d71a4a15caa56c1150d120ba29bfc3eb26fd4c6698c86e4992f0f6464b41e182760782607c3d9018e303aa55c077224552a685c8924a94f0edc17d54a582ea148aa51c15317c952862dc9172a93f506493c51858be2) (q (ReplayFast.packedGroup 6 0x314e61095630ba2493a610c325046202f402d84451a4e00bc6108955864a08c41168d0912aa04246b04c2180b61d1c8bb8c2124c23652610c05b168e147c90340bd864a08b4aae8c21064a02f46bf8167194e1b746d7853b168d02f61928c53062205a40b38c7318ba02f436e8c8098a71bd437894ba98430c94116874a968f1bd437985ac8e971b7c63445ad8be61b32192cb47064a55822d2c6f50de614da192c807064a16945a385ad18061b64603874b181514de2f885370d991d2e37a86f10de619c45ff872d06fa43c22d6cc65064916965a385a50b5a11b402c92088b5b2d1c19281b718ca16b421085cf0cf61bdc2b783b11a7a35b48c2918c8b5b16943c9874b0f1e443c5a382030b5a11d42398d1e8b5b16b433d8d1e8b5b01640178cd1010a13ac69e867101fa16b46b445a580b22d1c10185a508ea11b4622920f1ad234f42d6c4db1899169619286f50de230845a38c530b5a080c02c920f0bae07a418f867b1ada1b6464f802f0b4a0af4aa292010e91327e37a86f31a6a43c46974c658dea1bc46104c5380b22d1c101920f18a6554262fc74722ee49ac8d34c53968e558c02c83250dea1bc42f58c5324164abcaac86770db2317c632873b297630e2632c6f50de252ec6d04c5f8b9e1bdc378830f0392368461c84c90c99314eab185eb0bda1bd43788d550db23544610c30f29752d1e63283250476201c5fb8ce704061bd43798d6102122d1c3398d8d09b635148c18c5f063e00bc014802b21e2349c6178c771b2a026c19392e7193d2d1e192823b19ce358437b83af0ade1bd41d286f1036e0a7c629951d09be308414385ed2ac616a469385c90b9a07446c48eb91b2212c45b38695168d3196192823b100e2fdc6328d27198711c46b04c65864a08ec4038bf718ca32966a28c9188d63582632c32504762dd6ab185ed1b1a19cc6b049738dea1bcc36686cf0a3e0c7c64a4325864a201c1234955900e080c042954f02d225164a28d76864b25cc6348325100e0e741d283ab0ad606dc2e18c8d12aa179430285e3069e2dd463285430b02105c8bf4c65873a0e943798c65082e32445cf8b9b19371acc6d94c918de60d8c5d886b51b65319637886f30e5a2e9e0d4815a96eb0eac1d2834f036e170c646856b16ea31946aa8ba70a861b6caaa4c6588d635cc2c08d5c96eb2dd42c0894b1ab125560db85c3191a25cc63483250dee1bd4ab185a912aa346c017929f04061bd43798c650d9a14ec6a04c6599b601646aa923d0f261d2c04281091a7925566488467193631941d583a5069e080c379895519ea16046714955864625543598c9498cb080c6798c65052a36aa64dcc9108ce080c37a86f30d9a1b3c28f853b063e338c64accc3234d324669185811a7125ce4b98c69064a201c0db8bf70b8632345f58c952ac6324264acbdf0bc2019c10183af074a1bcc1d585e50bc60d3c60382a117fe46bc19182890f262d443e892fc992332345f58bdf0dea1bcc6488c07192a554c5ba4c958bc2019c10186f50de61b347bf86ce99232fac5ef820306464a7c8c14c8d8dee1bd42119454991716bc239922a98ff108c8c24c6d805200ac6084c699a0a160468b4c658dee1bcc333828302fd25ce40385f9048d25162878c76864b0eac1d2834d100e080c2b58247154a25142e885e30bce152c1928d830b0236ca192cdd7074a0eac1a68973064a2e9e1d783a505421bcc66d8d4d06463192192c3af074a0a843798c69191633bc192852516a2195c5d34c698de646bc19187930fa246ac6528c6585122d465a786b316a125ce1d783a505420eac1a68cd3191a33f468883270a4a555a4a5cd3908ce302a4a2c1b707560e941a68807048e170c55286f70dea558c2d489730ad6108c2a583ab074a0d34632894518d2252c6038d5508ce34d24a5c6f312960c8c1938c8c98d32f7c66d846719ad319621183ab074a0d34101846118ca160467a856b0846152c3798db30646252e4aa86b3129531966698c8d19fa203c68a497387560e941a68d0519c6108c2b5854b19361bcc190895512961acc6c149458ad6108c2a583ab074a0d34379894512e625fc35e8d1519e60c846554b7597e635042338d22954b1bd43799250900f1bd41d286f3075608bc11c921d100e2a941a68b7526ae31941d583a5069a1bcc2b585450da131969688c650a1e31a467e9565192931a69688c650a1e14342348d010dbe31fc0b28ca698cb31942328c9119f21b7c69881650a2231a2632ccfd192a059463686df0a2235425bacaa5100e48742308239045e557c9878b7518ca559c36e8cfcaacf119436e8cf898cb35542328d3496eb15ac2a58041073a0eac2e784430a1a143c18b81df192e2dd468a8cab02ca32025bac39d07560c5c1d2834d0dba334c6468cfd18ca0c9c2928b75024229c2ab2c16518d9555e1448b4ea93b345c36e8db2954b0104552921ca61f555c6824aa588c245c2403d21d100e1184a4e4807847a08bc67382391a12327c19083a5075e080c020921d08c2557c6a283ab069a201c963829f18a60a1c0d18aa50f261f442f08067261d557e037921d08c23e9aaa9c53b0d99487611c822f047a080caa98d0919ce557c6a2921d047a08bc10182392aa6339caaf8d4502fe08f46ca955f1a8a08bc67382030dea1bcc1448d8d23060c7c87855638dee) (ReplayFast.packedGroup 6 0x11142188bf68b5f0c942d785b317be2ffc10882948b6717e422281c32ac617dc33c80bd064a1bcc02d82290b6617cc0848085005217340ed8c108be71d1caa38c5e8b9b0a5461b45b38cf202f46758cef03b6225c60d45af8b5e55840e195630bd619e42e6805b064a04242d995448b9b17e40e185cf017a00ac11881db022631ec36e8c9f1a1916ce192920a8463070c2e780bd005231b464f82308b5f070cab185eb017a3aa460386dd17c60c3c4a243b1a93a3662118cc2f18761b7460f422b993e14620e1c1c30cf20ec20e1c5cd038608c46c4867b0761070e2d9807d0762201c0e18325017a346c3998d45092e08ac6a481db184a12cc1148b048457070c68d87331a8a16bc1d885b300fa125c20c8807064a02f42b786f1096225545e08969160a1f04115821719fa336c63285f31aa2353430a85d30d211cce0e183b1017a170c2e68d490cd646046a645cd900e31c22d9c1c30b6608c41d888070cf231c46a445b3838602f42d98beb0082022c2b78a548b67201c2d985cd18e22fea2e6cc5d00de010405e87328b6702f42d985cc8f934a5428d4733890e02422e6c73308461bdc37a81b717ee2ffc2f685a90b9a300c36c8c070b4a2fca399c66b07611aee05e85b380823af21d8c1c31a7a08c46b085b3038634f41188d6108461bdc2b783b1036e17348c28c651ade1b7468045b39ada1b646b785a51ab90c76036808a83870c740e185b31ac21aec6b68229044e08445f78d0119be4b348c646bb8452089c5f780951a0116ce2229507063a170c0e18445017a1bdc37a81b70bc616a400986f70dea178c399856f09be07ac66f820f01162fba18ec5b30386201c22280bd0dee15bc37a86f3036e1aec18e85c30bc61ccc2d4801324da308433384df03d603cc3e48ceb041e022c5fd47c9874a1bcc258898b2462233a18ec80718e20c7433c8d88863b1aec222856f09be070c05e81eb0f9208a418e8bde8f9308440e145b38b661aee22295068b671aec05e85b31a4e170c37a86f70bc607ac66b87330386083c7268be68d771114356c56f09bd16ce0e180bd044e08a41088cf917ce335c03692370b650c760348e4c8387070c40386f70de20c74a478d2a8be707ac26f45b398a634d2218c5e32a0d0c760e186791a3d070e403841b064a02f437b86f50de21bcc0db831d007217cc2d981c30b8610c42588b0f11da23ac588842f0b521f042e885e30bca19ac3138dab0d5a1cc2218c1c30b8617cc2d9831d0072047419280bd0d764d542188c650f8234048bb816917de010424891fb262632644048d6e8d77047465241c3863a04742b581c30be616cc18e8039100e106c19280bd0dee1bd437886f3036e1f246b084b1161e23b44758b11085e189c2d487c10cd617443de8d8d0e62467c2f58ce71b2a1aec91147c98cee17ce40386f70de217cca478d648be70c7408e9355063a0474403856b0a3619ec2a68c650b9a111405e86f70ade1bd41d286f3075617cc35587c911e22c5435a8af7069e467c26e47c98d561bdc37a83a50de60eac35986b911ee2bec1a7874ba33e541a2f9c5cd0dee1bc432286f31b124c0c089431d900e0c9405e856b0be64d4428a831d0e9612cc640474b863a02f42f993510ad6145440383250e9602f43e48af5193e172433d8d8895eb02f49a88af50f922c340ed8c1f0dbe30ba586cd0d0dbe362257ac0bd1b42076c61c47c9817a4d4422287c915ea2c3461481db0b6e368257ad0ad0b860c9405e83a50de60eac2b5849126162c2c94a93130a9601a41a88b0703462bd493186bd195530a619280bd161a076c5fd805b005e48ac08491948f930c9405e874b8962320218ec0bd0be64d442b585150096201c19283ab1ada16dc3a58d61215a510c63b8f8d1aca320425b8c29063a2fbc02d802f24561f243a6808501fa54246264c818aa62c123a5c5f30e9619dc6b2474b817a4d446b685c9193e1d2a63bc5c318410c7663880bd26a231dc18e8d6098ef556c6804c718dee1bc4a474c11852a3672586c5c30dee1bc43228c328be731c46088807064a02f42b5851b26aa173458685f318ed304605e84b1096631ec0ed8c10961b1bcc5828b110a9e2c3498186b3190117ce37b86f10cea191463d433d8dea1bcc2f9833d0d9d32962b5851a993f012c9a24c919b3231ce36c8db098bb31742b5851498bb02f49a8935491032204317887698431bdc3788644900f02f42b784cd03b6132a192c32508c202f430843259842201c1928ca517ed3086192880723162fbc2368d3c900f118405e80928a6f348c6a084631ab90c962308325100e3082192c325046214dc6938b7584622dd229bc32508ea14dc62e86dd0db2344c6328d6c98bb108c0db86f70ade0ec42e791851add14de37a86f31a46314c29b8d3498a71b7436c8cf918ca34c2610c1b7064a2f9c2e784230dee15bc1d89185180e08c45fb8bf30a1a251636c8c02900f02f48fb4325864a11bc2398461017a47dc5f74325817a08c46618bf708c247da118c1b70b86323205ec807017a34f40db8325128a1734403822d046254324aac02f1d75251637b86f50846545a403c6790cf602f419282310dea35146c48673084617249f68d8c817b201c05e8bf3017a201c2c08c0a817b0c9411880bd19220c9411880bd00b611146108c530fa61d344aa802b1289)))) (q (q (ReplayFast.packedGroup 6 0x8fc94a83b1a3f2146a1a5c04322e10bbe2d28d84843f087c68b82ef154a36cc36d8db1084e3612177cd17017a1bd41ce86f10de60eac6cc86df293a36146d88c4d0d9d087e10f82ef1ab217d41d88c0b1a2e059c6578eeb1b090bbe009821f03720ec468b80bd199e1bdc1d786f5073a0eac1778d990bd216a42df85c10b7a53dc6d8894b1b4e09e4178826316390bbe68b83b11816162410f834b2939087e18f8d17017a333c1d88c0b043e00b41d286f3075633d41a7834d254e3564911878f225e4ce46d88d8505de14ec0e293030b6236622c4c167195d0ec668b80bd199e0ebc1d283ab0ad608641d8806900da01bc0358c5b053e33d46ac8caf069a0a1c1908ae51b66152c2928b4e876336141d88c530ad6109c62e8589046e1f2262ec6f5074a1bcc1d5834f069a1794aa94427817a1bd41ce86f10756109a629c3b11b0a02f41ce86f50de20eac6298427884e50b2629caa51b66345c36d8db08763345c6c282ef076131362c6842723c10bbe05e8ccf05e20bbc6268db0876336646c283b125a2356405e8ccf0b62345c10c8c530a1a34e401d84652299314e6cc8d170dbe36c2626c51119092b9605e86f50de62b9492891c89877143c6424c398b1a1b3261bc203017a333c10d82051816550c67a4c2f86d60082614c4f50a9a1452263c18f0a2e146402485cb098e110a612d1e522553086009827d04f2026c8944c1f80260ff412882dd05323ea40bd952b283e0094a68944898370e9c1cc831298330dc41ba8aec9823004c18680349807003c8f744b19806304474884b11d0d304625a84b72045300e8338e9d096640ca5f9c3bb19952c3e65785251b651e361dd878c92db1004391488b87ea222a475c379228922961fb90f8914304740c2488b86f24cc2440c3f3124921de6f9820904463faa438d167043208741028fc88eaf41e433890708e67419c35dc66d20d116861d78c028b3711a423a8e108027004c60c4593873a0ebc05e8276884f14441894425a05e413c2338e3488470f2c587442184c639e214ecfc104223e5a0ecd4bf2741006e45087810ead004e00986bb0035004e009859b0b42199c5f98593084610949e084df0c4a0a7414d802721ae1bc43238421084e48c4452401383b2004c60885530e6616842c9864510e221dc44084e70bfe41c2438c8eb11151cce4b6887109d61cca445c4ed111530462c9859b180f154c3044c03817a09e24cbd3b72769004e378801321ad2296452899697ff02f41d7839d04f110862128421019a13325f9c423084a03cc26f4bef82d23bda5f5c3bd19250086a9190bb1215006e211801b084a00848c384dc9117108c210888b204a119446bc46d1c25222e21184212032255482246bb82ee1aea213c88b084e235a5f3c12102d52f8e886841697bf548c09e939a8e07396472b82f104c61c0a5bad0c512152bd61f38af496230f740c74b0f86f2494a586c3bd1f4125fe1e5897e960b324c31788390fca12f257ac3b728be518a578c2d706be1ae49bf41e38d6a0d9c0f18fca94ab242462a498ba1ba06124bfc2dd06f20c5a4bcc3bd1995256616e837907ea0d324a7c1c90631232e14c8386916308f40ee41d983b2160a452c4271161076660c8423084a137c2d0859b1196199c07981d90de21cac86b869182ea06b20eccc190846109426f859b0b42232c33380f30ca2036c45281d90b262564305872d129e1a4445893471115253e46b899725c222d44a7495983561cb2009c01b002646e401a49238e4e160a465c8cb0de61ca457890d6919705d435d48a58846108424981d9119625640d588a50b061cac4bc48cb83b2108c2128c1909be194406d892302ea069c35d88cb12fe0f9485b492383b2108c21284df10e210240d6819d17ca0ae449149798d2225e24b4c3f7231116d62da954a8eaf098c43945f38eae038a29bc2611d39047e01d811e884f1a442f98423084a109c0ec87330b02118c6ab8d590ae5076621184210a6e076486b45378846108429b45f38846109421084270be614dc0ec85728be710842c085f292ab11cc97b494587a607248ee90da8e971d2c98248f785ba0f4c9c548f1aa4a3072476c809264123ae00d80130119233e0d981b50725225e2bc938318cd1cfe39f867c8e6716046b88d7321ad1a4634885530e65202605990ae900f047498247c18b0240ba3c6c3e708151d2e87a8c668e67108421387330a2e1d1e347811d01d91cce21084270a291aee37990d68d231a444b6946f10e11a4621284212782133430ac6250bef029c42c45f39a6e34e486b45cd807a357a19ac335259516ce30c861d054916be2c685970c9110c60c480d504ba1bba118c4610b7a43da055c4b3015508ae2f888108387013c05e872f1d7d02f60e180bd1ab9070e2c08d73017b070c05e804f0ade08c4115848d11d20242115c1c32ac608ac2f885eb2a0d0c961e490df18cd08ae192930f0462070c2e780bd0ad6025411543258462070c192848f091a35da192c1c304621aec05e804f0ade295404842318462070cab1867b16ea35142f186731a9908c622286f70386108437a85cf0e960c940e195630b5e10c408486790ba202f42d985e30bd6362467381db041e08c48d845b38b6619cc67745b3821219e40e19563017a0c9410782951b3a36340ed85e50b9a36ac014878c8863) (q (ReplayFast.packedGroup 6 0x305a5f1c57926862f8c1924c33887203242664c1791be319c5f1c0a70c4a4b225edc3f3217220fc637871901b619449374bd5a18a25e25c3c4a70cb213823acc6d304261b32009c0130eb12d3e0098bd481b3004c06c4b21802654a258fc0131a652c3e0098dfc95cb004c89e4aa58026363a526c013299925ee0099486824b004c0924973802653120a7c013029d252e009948491f7004ca4648e980264fd232dc0130cb507ee00981fa91cf004c95448b380264ca2458c0131f79203e0098e7681cf004c073475380261d4a406c0131b15200e0098d528f9b004c73447c9802633a23a8c01311f50c36009830c8e6b004c9f6470d80264f1a351c0130d451bbe009911e8dbf004c9be410b8026042a36dc01323691ac6009919e8d5f004c38644c38026130a315c0130e6916a600985a8804b004c012460f8476534a2c4c3cb17c51136021806f0906117c2918442884f01044584057808a4d3200dc01b0b02015c33d8d5c87630404071434b8dea1bc42b586a90b96145a10fd1df0a2d071e0e386310c5e2c7a0e3cb870c662c8202bc1c70036087c2c086f10dea015c1d8942d0ad6293400980bd0dee1bd41a543b1802602f437b86f5073a0eaca7b834b869616a42f482410c210d2e2ce860e86631bdc37882ef8b7a191214ac5bd0c8d087e00981c700361bdc37a856b052a160410f81b90bd208dc2d487510b82145a10fc01b00ae16041d7839d017a087c13b86f70ade1bd437883ab0ad60cc47d794f705dd0cc600d829500ae0cc41d583a5069e4a9ca8343318de21bcc8b891f103521cb214ac01b0b02015c1d283ab052a2a947ca834c852b0a54034808d007e010c9aa42958ad6151c1d7839d017a087c13b8da50dee15bc37a86f10ad60a54177d42d0a2a170461a8647099d0a5602b856f073a0eaca7b8faf09c9087e2b7803d11d202320e3c01b0b0235da0e2c631157d06be046803f031d035e05e821d042232ca055c0bd043a08a45ed4091843a0814673408f916622ec15588b680cb02f404780651991023e1318261186501961328c1680af006c37886f3082a1cb200dc0911b32015c00d8c37040602f4667856b040a33d42f483b080af006c10180911b3202f46678d85038e17a41028cf4803701946c2821f00ae35640488d99003607140488d9900ae356400d80ab0b821bcc2b593131b66023c657854b0a4a2c52055cd3908c635ca032c01b0122366402b8d59043e15ac03285e5154a02ac19f8545052a06ba032c01b0122366402b8d59043e15ac03285430a960a5406b808fa58a023a14ac0571ab2006c0488d99043e071611f808f981611ac6b940659b66006c0488d9900ae356410f808f195e3614032823f1816252c0b18c3a80cb087c02b8d590122366400d80651b66023c6c283a507561ad457b83570bd206be0e380d6811f02446cc80571ab2087c8a78cf50d6a488c3c7912f1b0a006c0488d9900ae356410f808f01af47ac4a5408f817a035c6674065803602446cc80571ab2087c05e8ccf0a3e019467a80ab1b661af40478d85244608fc3c7894b225e035e286850f1b620a2c64240ab8dea1bcc2f286cc811f02443088d9880cb147c8a78b47161d006e0488d99043e1bcc032851f003633d411a8b4719362c2a00dc01300ae35640488d9900ca1bdc37a86f3011e36b42f1801b0b5225ec28f86f50de61b3464d401b817a333c2e085bd1a72006c6d3408f80ae0a546ac40658122366402b8d59043e02ac0478dad0bb201943e9879501ae449467a40d78ad606ba032d1a7089a33d4032914f195d023e00980ab0122366402b8d59043e02f466786f70dea15ac2f180d711ce16a42d585c11a72023c3e691a719ea06be8a7833d0a95035e2f186f70de608d467a85e100ce469c3e9879503ce0a0c33340ab8122366402b8d59043e02f46678b07046a08fc67a8c0b0bc2019c8d3802d0fa61e543a693f08123361402b8d5905de087c048833d19ea035c02b8d5912e617ac2c4409180ae35640488c0b08da02f4667802d1b66035c2ea85b10bf2106c0d786f10de602ac67a8c91038a0c7c1989223192a369c3c787950d661abc897858b179218ac40141c580ae356423680bd199e00b42ea85b10de60d2c21386b9038a4fbc8bc9172884f32543598b9e838b09742fc8c9108da02f4667802d0baa16c420d81af0de21ae435893ef0f9a44bc40681c50c560bac88e8da686971bc43798bc90d6a2e72198c0bd199e1bdc378940304ba14343778d388157004c2fc86f5192219c433b8dad0662369a048cdb301ae087c04892d300ae356467a806b01ae02f4667834b015634e493c8c3d22163a921a5c0571ab211941a58d38812336cc02b8d590ad632bc2a58525012233d440782ef88d235ca048c0571ab2087c119806d160e024423280431a71035e05e821d199d015e05e8ccf00ae035c10e8d9881af015c61b82030ad6179c8fc851b0ad6071c28c4057843e361402b80d71b32179c8f9850f038e32bc642823f02c6302a0a1c06f24f1035e6c2805705de36cc055c50d18e5015e0558c0b084e02f46678d391b0a35cc08486db1b3247cc65780570286098c06b8da68db719ec6b940ab884e34e40378d73017a333c05592791879109e69c84271b3211bc6b945898ce236b2213cd39084e302c2388d72884f179c10f856b00de) (ReplayFast.packedGroup 6 0x640de840f08410c1e4718307079624442ca85a70d5215c41e588fd079e223c0db841301da405c7e2811d2a910c1e18388e288430ecc0ba8a5100690c1e20983cf060e29442104a738c622532210c1b704ca1082528c011003e033a471c1bb037a1c0e52883b2860f009c8748307079e0f2c425887d10c210c62bc942918cd0c1e01390e9079e0f2c1da8011004606dc00f80cf14e604cc2188add060e223447188f311ba237c2bc81210eea20f4207870295bb29cc0dc81b7081e0902218c023002204cc0dc81b7058210c403f8dcd040a373a539c0110032022c539840f28c929ce1e783cb036e29cc0838fb304c2165400880230b4e04cc21886a90ae23c72539c23f0406004400f80cf0b46165400c8023036e02340998461091e191c7448e751d06495c7304a518022006400f8175019e00d2523c1bb037a0f3456f95010765290e32183db15bd28d60dc8019004606f40ac938902b923660088023115b06ac099489b8eda20cc60b487182fa06b2417c1910359203634782fa8f870f941f388d88f3315ec9c790d510851e16076889a8ea7048478347358782519a36ec35d06c224d2358c1750de20f7487445b38b3a06e42d381bd069a0d4c20086cc8b4302040b7457191fa1a54488443191fa048444743118d924aaa183c8dd01622232181c6c50e3d0b4e0f691448597547c6da8dc502063942113c0b5016629820e0d3d913ca18bc4f440e781ce54ac2d083f71f5209441e583a9283e1d4420b81c1062e0c4c0e4882f061a4cdc16981b7183e473c1818be127220c1c33291cf0ca205d42b68177044e0b2c57d86b916290c1e2b685810a850b2e8e781770596542a181c0270cee364a165c6510ada2fd487981350a960c0c60682cb15f10c0e58982cb8d3a23a2113ca51146a291c5fa9249026a152c5274225844a377c7a481691de908961128dd102ce3c0a112c16502c6381a075c2a50e6a0a7a073c0eb03820fdc1e5841701ce08941399158844b5054073c0eb07ee168486583cb21d2094407390b303aa011c5a741d399b64f72073c0eb07ee09441e58d470b4243a40e08fa9082e09cc18c85c503a6033406280cb099218ec5528751101a4cdc16987350ea6178c97c849712d221c407382250b020b2a0e9c1c101d609cc18c85c50d1e189405383f70b42432c16a829904a20f2c6a38fa9082e19142cb86190b66358c3a8822701b6031c99980490f864d040e981a90b021ca49e285170d9e0c0c6f48307062229cc9b88a70862349d4544836927010c1e5208a4314720da4864430389e20c0c56e8ad7157e2b6435a84eb18790c0e1818ba526e22ea2181d275179e1ae48ad41d383521ca40e98de91466284c93a89c283a726644d788b5134503ae2d0829907ee432c12883cb21b609dc0e9830315ca03ac9ee43038796094413b83f70b424a742e48d4721d223a4113d1c500e622920e0c2510b420f2c1fb81c11df654ac1d941c18b420fdc7d48251008a1d440e090b303aa07248c083f704a2070485983cb0b420c0c1d9830d044e0b4e03a807b053d089e12881c121660f2c1fb85a106060ecc18682270ae2132c287933703920c448d98adf183e062420b84990e520b4c84a8bf085a70fdc128933702ee08941068cc700ee2f5c9b292da844f0fdc12881c121660f2c2d08303076605ec0c49326844b22b454941c1808a16841fb8fa904a21d441e586250c32009c6a381c10992171c8ff8cde83831684312802705320fdc0c482510d62163432091ff053e0894113825107ee0f2c358864123fe0a7c2de858d0b561684312802721960c1c14c8d4704e6011412e841705d6102414182030f8607bc04684610e5230a43678061038210c43c2879905a6338c36e8ecf02023fca36ec6dd2061338e81681011db1089e1fb83cb0b02105a112ccdb2489086610c8ce3044e08946f74ce384323e741148dea84330864a1048ad96162c248798a4a8d630fdc2d08625004e432c1e590e9008a2d3a2d0c3cb075602f418983f7075e338c13b8189283e0c542d085c5023a1a3c00d86f70dea1bc437985110a2604a43a886b10352339c44380ed11a648c44c94887910e48c44564ce78b5231342f1849299c70f2c1d580bd0626047418a868f0dee0ebc2b786f50de21bcc1fb8417035606a42c0940319ce04c428981290996338c0328ce909622972674c0ed168227a45518b3b224e1dac0c14ce787960eac05e94d699c7015c3a88cdf8d620a7a66dc01500160342669c45123d133469cb930497a72f4c0cb44cd886a13342a985690a2d333e3218ccc894709642514cc98d4a367ca0a4cc3a3ce138c09a865117e9329e2c087fe8d7f1b1435f85a8994b0f9c1ba8c9ba6ee1dcc3c64c99a47e003c8b84c91aa661bc40bb929709ee128427091e919223134283870e992b0f7409693bc9923128427091e9189a132a642c251018203ac9cf4c818e520fec390498b8776262c3c64c7b823a550263bc51927e61452639c3e718e30edca354c6d8eda20cc98290d30dfd319639383d70e152fe6390862b0e4509c632f86590b5107a6016820900b22fe40f4426b84d609c41d94c5f8bca1a242d44c5da5124452107c20f241d316e04d80450025314e35293d3282918ae2f591110c3218aa626c6190bda16a261ec31f028244e47b64c3b8afe2f6a61bc76b1062))) (q (ReplayFast.packedGroup 6 0xcfc9a141e3811e165400880230b4e144444c808f03c6103c184840909ea151c36e88b711f91b761f083e70f86054c4a8440f86b20eec205882b0f6e1a3c3b6840e83c70c2404788990b2a004401185a70616078c288430b87ca0f9c1f088d313261c0c4a641e386b20eec20587b70eda13d42a3813506160dec0a988d317a615540f1818507f31a3c1fc430b89ea151c0dd80190046055c0bb86dd0de60c1c203857305fe0c2ca8946dd8812201a19fc62522d90c261ac808f11320eec00880230f321ee408e813306120cfc3648307129a1b74469813b17e62f4c3db8555285d0cfe27a83590b3a169c367833f0dc24d923dcc359081242f434787b9100f1cb441647b98d9225345f988250f711e6604788990b2a004401185a70a220d641dd81bd036e1e6436488b7060e1b74205882b0f6e1a3c3b6880706351e661ac84090b3a169c39686cf06720dec3cc888f911e22de1848861861642f23ccc59d0b2a182c00881bb0032007c47a88c30c0224546cc8d9707a62a92370c1bb13261e343da8c2711a622ec66045b3811e16862ca80110046169c288c6a9026642f20f1c3bb081620ac3dc88f30e7a180437040d787a6238a047c799113216840478307287e078c1e982d110c1023e011801902b2102406b851106b216cc04745118af20eec45b883d0dfe14441f2802128ce24e245bc3bb0e861dd44859305024222fa06bc1bb036e035c46f80a706ea436445b40d7804600640ac840903721dd441e8c6711ba0d64a6d88e307a6035a46ec775107a319c31281bb036e42cc45bc8dd07ca22da46ec3bb08161edc41988dd004222de16388b68b43168447c893b0b2a169c35488990022008c0998121121a245e2a98c88921b25d4008801910fa02340408dd30b0237522d0c8f9127622644c2857718ae226447c893b130a0db400880230ede1d94099812110fa508c05985a11cba154c4ba4905930a454443e48f988121e6447c83d311fb0c1c0d648f9858e2442169c37b05a5239634787b718f60c62471c1bd036e238618a8747062523763f3890c91b3230c48a487987ce0eec2bc8878911f0f9c1dd81bd036e15e44158d79131521e6415935913151e6644c87990b4e167436681b910f20d6451a835290f3223c1f388791936263243cc88f07ce0eec0de81b70af22364415898b0d1e1a5408e893906360f4c48682c510f123661f38c9a911f169c2ce86cd13260dd42bc81bb036e230c48a88d90eda20cc46f8c670f7e029c312888f127923661dd81b9037a1d8c3db840b07be0d3c1ab8135287e05b4441893d00fe0dec47a48c3858a220a3ccc899077606f40db87991326254446183e117e620ac3db868f0d2a1db449e9305023a0c6c1e98915191e220a3ccc3bb037a06dc1f387990f1a1ed43db883f0eda20cc9bb898d064a20ac98288df21c21894347811d014e24e418d92c907a6260405c890c8f3306dc1b1894d128e1acc3cc82aa91870d8c4a848bb88a2006a44cc2d11095223e1e9827e911b0ef466e86fe90ab0ef41b68b750f7d035e06b836114e520ae9ae840a8f631ae4371430782ee0c1a3c2cc3b0f691c0e1ff81b9037a054c65a46dd87ca0f84461440fa60a0fe608e90bc879f1c9c7c943bf816206021b3c3d5031d0c1e379840721d10aae032819a84bf102c41586e48337066c0f1c2d1058e21520cdc86b05922412047c6dd011d035e48283611201023e499836b1281019603283f707f6097c2d3806507f60fd42ce86cf060e035c1fb83f907be06e400c802303c60dfc0ab808f0afe0aac47086b502763d14143828903350aae0dc81b70d6a04ec79e82051e89078e0db8065072a035c0de8313062a169c1fd83f50b3a1b3c18383f703720efc1b382ab03c623721b3c1b9036e238435a83671f9608147cf42ab85561a9408e868f081e23ca1dfc06501ae16547c483cf07ee0fec1fc85a30b3a006400f86670c12122407a84e2860f035c03283f5072a06f40db8901060e23941bf831506261a9408e868f129a04bc3c2430787ea0fdc155891881af01941fc80d707ee22ec45b82af109d035e06b806507f60fdc12fc3071229035e06b806507ee097c03283f507be0efc48082af10c90efe1df82af293623f21dfc6eb02e6218442a86b52419097e47c83f507ee246448b86eb02e604ec12f8779282d097e1fa83f712320d7416b83bf07be1e7412f83928ae30a341448ecc81af1a3ca9d80d6860f0ac449840d780ca0fdc1fa83fb07f215c406b83070c4a0fec1fa83f90a221c0c34a893d0afe49fc421883318ce06ac44c43078b4e0fec1fa859d0d9e0fdc3d88631060d1ec6158892c8e071a5449945118d2a22fa183c1130d2a24f435a8932849b154c2c140d7932624ec469894d125a0efc0b9857f049a1ec2032c065060e006c2ca85a70de21aa42b5855311b21462032c307073a1bc42d18595037a06dc06b837f062a0c4c323868f023a04bc5288065122203b444740d781ae16742ca860a88431ad44a640d7860e0e743788091079e10841bc80d6884323cc0de81b7062a0c4c347811d081f04bc076888c879f0dfca3240d78de623d41ce859d0b4e06f40db86cf11ca1ad406b8d95062a0c4c288930e81af23942d386f30b3a1b3c47a86b5082a36ca048c1b9036e035c0488cc4860f0c1c0dd81bd07a21c0a183c3070376) (q (ReplayFast.packedGroup 6 0x22524c0c3c90832221427580b3160925ee64988748acf05cc20f841d0ace1dfc3ba819901f6061a4bac451115125ce3178c6692d3227c39488ae912f18bc44b496588a2330a4b0c6b907d6051c54a4931926242a4a984955835622a24a8c401003d253620f841b027a14a24a5c3cb2349251e2f384e290233cbc4084941a82a1a946c0493d85ba4e1c18d837b244124ee36f851a92730ddc60c428da17220fc14644a389420f74a998c9502ea1bc42b988831162128c27c82a7101e502c949845d004924d620e841f0e6d24ce8e88eb7228524c62ab85550d66149a496c7c909c24a243ad865f2a35246e07690c3023a20ec92092fa923301d441a491587fa0df49d74911882a039a486c80f055124161cf90ea8e7f1cfc41c41e5850e017c0f240d78b8a186c15340118022035a480c01118b523f60088c9091f700446264271802209c235fc0110d7d18ae008862a803f004400f48f98022307a47ac011184108ae008822a8027004400940d980220362479c011191923ae0088b2091d3004458748e780223492472c01112f50496008812491c700444b948dd802231fa0a7c011029d168600885a091b3004447d48b1802223a232dc0110cb5204600888e6837300440dc480f802222c23e4c011101d1c3600887c88b3b00442ce46ef80221c32351c0110d451b7e00886ee8d5f004436f410b8022042a2d4c0111021130e00886ae8557004426142a7802216a2012c0110049088e926870a80230aac12e80108417189442c4209854e082c7f482091c81082e111820b1bfd234e1d187228067025c0194877a76a265c83b84731c69085e43b8df31f2e085c7e0421387a6084a462d31d2a61230e2028722917f13d42a685469177100c03241cd839a31aa45bc6b326324dda459c34706820eca02ec05d012e47d244ec2e3275122662cf8648912701ec427488f8b1a110a443c5231081220e27b929690fb0f74387433b8b7e16f4384426f84de09a41a14333801e002c0ae411b86760ccc08d48799e0a058c70440eb87fa0e9c17280ea8d1b15eca974307860e1a32135c0bd04d521ae1db8c2e90cb05dc90b4039807210ca430c46f12a91e461cf879090b70d74a9c484f817a3cb2107c059041d06f60de8c5e909700fc73548258a9a4b7a3e6c3cd28551f0e1fa88ea8f7316fc8f041b7874206da213c5c3084d1e6631d8ce08e0702f466246e186be4c6a2cec6f1232d07ee2ce81fa8d630eb4694425b82f2096a346c1772669168e1f5949a8b4310044a5459586d24a2a2b8c3691cd90bf605e82fc88630b847c841cf87ea515a0ddc3db291106e620088b2836f0ebc3e6417f886a44aa06bc6bf0e41033e172868c812313d4011c54f2675007e3938bf880331a5483d40118556168c2ce81b9037606f4008801f079a2b7c31280270122008c06780650cce103442d80190ae23bcc1438fee80470f3456f81bb036e09dc01180cd0b4616543224091837606f437983fb0765008e011892d057a21f2011c1bb036e0f3413b80a715be189442c8893057a212a00fc011055606ec0db801f15be09ec85983db07b2029c06b809112c2008c44e409181ae029c04882b907c6226443e857906da4d0a048c899125a008e2bc944b11bd007e00880230576007c42d40658de2524a011c6250556168c2ca80650122258401186448123033c43540658c4a0aac0dd81b704ee0f6c1ec83d312c2227421889348047029c06688591139004601182ab037606dc358817d00ca00444b080910eea20f46338625216650fc49a40918af206ec0db88df18ae029c86c893480230a0c0dc8011037606dc45285a1079a25a45ff801b04ee46ec23084ad0992136c04881b9036e1b840bf8cb3039e335a370ccbb039e346a032c6f10b420192358c6b1055606e40dd81b70dc20fdc2d083cd12d21bcc5ff82770b4616540dc80f30c8a033444346e180460aac2d18595037606dc370889c80470aac204870302fa0194381817d00451c0e2d18595037606dc35888990dc30f6456f8277019a1912358c0cf10961ac41fe84050806219444188b5109d1b7620283b2851b31bc14693a0806700cc8b591728b6715dc9a145a7840a08747f545a187ee291a07ac56909aa150a00fc2d1057a246a00cc019003e068407a451189ea4cea210c3c10fd9033e16880ce881f1544631419b88a23172067c0cf0356033c35881a7118a0af448d840507fa259445a894080cb004400f8065081e066a067c0650022007c067840f94860342185c5ff04bd01960dd81b700ca066c1ed827680cb06ec0db83d104ee0192184c3bb0aee06120f1c65717e9035e011893481230f3410181b9114a0fdc56f8a4721a20242047d2f319f5008e047854d011e22640f18309004616cc0dc81bd036e0dd443c88e301ae0e541a786c911b1035e0db80d7058e240206bc3bb07c250ec472882a8047023c2ca80110046169c288830903c6035c44c430983c6023c44c81bd036e0c2c1ba85a106120c541898513023a0eec20587b70eda24140c080a722550c2604785a107a624441ce839b06ea023c1858899182a148c4c241e3811e165400880230b4e14449508899011e0d640f181770d5606ec20783090de6101c18382ff10c1103e1ac888f0d56108419fc15324090c260dd81b71326220c2bc82c5122a0f4c90286dd064a) (ReplayFast.packedGroup 6 0x22141ba8857194a262c43d811d1309215e442886307ce1cd21adc80906b604ac3f4c4e710dd0d6e1ad8407080a0aec45e435b912e20242bb8419083a265400f896507b60f5c1ad87e9097602e442b435b87761d0c3ba8c1d12060d6c47f48978832107444b496590121abc4b24995901221fa4b2c2c710ad24de23b8c270fa9246e1d1839b003d2306202801e91730ef42ba88b890cf069c168884c899b10f49e2418587ce2302095c553099a0614095886710a221fc0bb86f1124622141f388c110f613d448d480989d6202249ad12b126e3ae248dc5730832106c22884a926ca406c21e86ee9183107c20d857b0d664f449bb48b98c5e4e0c649486785a20612266c18505a213323b8c43512361a3c6c3953f0c4a17dc8b244cd830a0ef40958851099a22141f38553034e21342bc8ca506ea21ec4c5882b09ea434a266c12b10a213340d3884c899b04ac42886f302ee06141de8553287e0dd443182c710ae133441583250d1e18943178d8710e913361f083e310ce0a6442e4185899a06a40c24701926a1fcc2944185830a04ac42844cd90da061626687df1172227c2a9892312c615e41e4877112ba061421a8775123620f434787010c4a361a45cc4cd02561f7c0d388c68fbf1ca412644cd825613343ef88b90352235245cc965035204ac2a98583082a50fc63e88c11172039c15e88bc830b0f242bc88df030a029c08e89968fbf13343cbc72d04991dc620c841d09d6225a266c98112ce093409588c7099a04ac46381770de21f7c3b58771107e1f943cb85550aee31844ae891d094203cc683870711f91e5e0b886eb0832107c20e87970af6257c291895d09d602cc25d47df8256231c2a987df12ba128421a8d0722ca24de38287070c86147402b88fc8fbf05c437587df030610842bd811d126e257c4c2c6a521792606395824c8dfb05c437e4965825622260d481ab111113360d3889e825704ac26689650aa6248c4b3897b8e56160a4bac86d055622124b2c12b0aa6248c4b2496987ba007a404c419083a45442bb880892cb13344a1c2d1110922be21a8d07098618f467288fa899b250c3758553115e133443d495386ea1e3249fc93f10f5250e375812b0aa6160c39588af099a0b444af493f8dd613323efc419083e10742bb80b30f2e1f7c27584ba8f5f1ebc25d46fd883e10742bb80b3269d04ae126812b0dfa2654375893f099a263a49fc12b0dfa2654483c553115f15fc1f9882f92ca036c0cc93490efa1aac423931708a21eee93b92728dfb04ac394896306230b4443f412b8aa60c4409585550afe15f44c886fd115e26044c4843527d61a3c48d46fd8356259c1ba898d0f6e20cc8ed87bf0d1e24fc1e3c12f217904ae188812b035610244a983c712d1133620d893112850f1e2a9897526e204d428888a882570c44095882f078e0f941de8907031205cc37484cd126a15d409a813d06ea26343da883f0aa605fc51a44cd8f6e25ea1e3c953113e259c3748173078e20cc49a8575025e257449b83c3099a4dc44af44cd886a30a434781890dfa189426943c787e60f1a095c31112a61ba40b9841f083a13344b383f302561cdc1e3c8430ef230140cb89250d5604d4207895e8257154c2ba895d078e04ac41894a912bd133618884cd0aa61eec1f286e902e6107c20e87970e6e1ed43bc898d130a065a3ddc57507ca0c4426685530f761df40cb8925026a26144c687b5107e28d40958bdb1321261620c841b02ce3c4c78584831ba51eee3dd897b86ea2632266c9530dd2154c0b9811d099a25ec4c28779106624d42ba83c7077a0f94483c37517a50f1e44f899712ba10d4a0280cd0a3a15a4483868f1a0e0f1c883497b899a254c20481ab12d225d63748173282e2fd49b887790ca224d44ba85752582229a266c9530aa6058c0b2897b082a154c0b18165027a04d408e84cd1486259c4af90bd09ea48143478c270d5620843714a438dd2154c0b9841f083a0ef448587b5107e1e5c2ba8a350832106c0958435280a22a480d8e1509f2030c064899380de0092266c165027a04d408e86e90aa605cc4c989350aea265c1de890b0f6a154c41f84cd146b26244c19439271d265e266895c9327059409e813510861edc4c6896712be50e4602498d877a242a4a9c6e90aa605cc20f841d0af20f243cb87370ed61ed44188779260a315c37f9161023a1a3c4a98985027a059448590bd12bd2616a0b819707ca259a4a9c11d130a505c49f897f12a526160b18165082a25ee20c841b1ffa3fd42418e0886230c440be8729105d250e0b9841f083a15f439b87f312990c462a983110afa250c3948191035a0f941de86f302ea0b4443d837508161edc291883312f5250e39486f30e2225a44af817508a221b420d852309ea25748c784eb0c5e411a188c729062221b42a983bd07ca0dd47d08bd310f604d409d92050d92219a188c729032206b40ba8985131a1bcc4c9900d032a458448e895f0622250a4c9c6e902e61de43bd8935221215d44ae8523129a257a4c6c6e902e6107c20d841d01b6037448e92ab0cca1aac271926f08a225744af85750fe92616374855302e6107c20e83bd07ca0ae44c680db06ea3e8420587b50f2e15d44c2498d87ca0ef40cc90b906ea4bd24c2c9850e3a19940cd892a930b138c937845113052256426900d02be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ac50283290b4520264d5885d145e0f441fb88090e56105a42ed0f313ce0b0c45a89d525c2284242bc251199d214609394048b47279c50285a314224b8416189d4865330fc1fb82510c86449c514876b0651213639587fe90130de44044829858e279c15d89f7059a2754a3f8809916a28423f1c3d90fc628bc3fbc8c10feb0aec4fb47e38fc628141de837512161edc6508833192628a23f1c3bd06da242c3db88330d2a1efc8b785750c4a28a406692c88fbb069c4d547db8ef2210c60294170d5604d444547d98e52108a07ac0f522751eee31588fb0a8500461ca839b0e464f2c008477f89ea1bc438491110d420e541cd801127921c8a380c659002116761bc80e68acf0eec0a3857d17a5152e27d8da88a631bcc39188d3072a16742b9861b22210fe667d84f507f21d6a294c43f088209c40d2926e8a4f067427144e98dde068a047c08f0eb512ee27a8cd3094250144809164891b114438c87170ca21aac3dd44818bca032623c860a8187030c064802488f316fc2de887c88ef13d420fc54f2229106e58893d310f910660978c5316210fe626d854a834b069494b438f8d6611e20d2c4f90f9106160c2847f0906120471b4185830a38842458e22830b12342479050825711dc0c2812b0836255c4af81a5113e069c43688c70afa13a44a641a5830a106c1c788c7030a106c436812b12ae13b40c2812b0836255c23b886d010205dc0d289670de6106425d895d09424a5c38084f90a0224b4895803d1c250e3e23b81850836257c2be8171034a259c09e894d0ff61dfc492838f07de0fe448e857912c61076393815e8837069423b812b083e106c0d5841d132225f40d488db110a15f409e852909d31fdc3ed87d8883b0aac09581a9083a232444488d510a215e4276885d1052233444d87d6883b32043558729055611dc20f841d131e04f454a83ef02be24ba20ed15f08ee107443d8665057a24aa20ecc810d561ca42be86e902e6107c20d841d027a14c43f987fb0e6e1dfc2bc889488f30dc437141a588f211dc0c2841f083606944af889f0af6069c46383f3027a250c49241a588f222241f984e908f2069409e81970ef644244a644e988f211dc4aa41a588ee15ec2bf88a9034a234223cc171030a04ac20f841b09d211e42bd86b30ace1f744ae8527221221143f188c718c2240c48e47e3883624c22b3c479025606a4359857b083e106c29387f70fb6159c42888c90fb313b44144567883605c449887d888f311dc0c2895f08f206a4468447988ee06144af812b12e21bac2bf83f310f6020423c898f0e5617fc276896488f305c420c841f083610742bc83c90e6e159c3eb847889d305c42bb87d909d205c42bb81a90fbb11dc0c2895f0fb31bac20f841b083a15ec35987f489d31bac23b812b12e22344274887a8f5f1cac40d44778a9a11da37ec45b011911de23b818510121ebc4ae44e989d215fc37e47af830a04ac4ab870109d221b2380c18510da0614095892112ad12ee0c2812b12ae106420e81a7113e15dc25d46fd8aee1eba23bc1ab0352219c23b812b0fba05c42bb88970e021f644bb88c9055630fc4be86250dd615fc37e4701895a106420f841d10fe1c044288c3f0dd615fc31290be8fb315dc20c841d097702cc3ec84ba8fbb219c23b812b114621343ee80810fc622ac39588568fc7106420e857509721f663f187d91051219e43384768f5f106420f841d02e202cc3d7485d8832107447644778b0611dc404c12b003623ba23bc1ab0e5604ac20c841b12d6261c45385ff061621d43eb84ed08ed1f76312862f187e22aa380c185025621d442689751012225c43f43f9883e106c3804311a4f618220c2c12b030a0b44437430b90661db498283f9218506160c289370b021f742ff896509da21420c2c185126e160409589030bfe259427682bb10b9061649b85810fba0c4446681a7114e0eec1ba854d130606144c4815f1226249c35583e3061524de2c18311126e24fc43a49378fba24dc4ca885091df23bc2914995926e04ac00d8409034e240c426885d07c60dd45f1898510fe21ec3938185110924de2768936930b148c0bb84a10d2244ea477c17902f6106420d8d3f1a42116c220802490c730ec61b47dd8bfe1f742c0896509da218c2a6887a8fbb0c4409587dd11de21d23eed2a505a2218c426812b003605d43ee49658832106c827902f247241da4a4c6a521c5250e8ab8528927f0c44095896b11df020427688ee90af106420d8856926f04ac490c08111df106420d88ee920712840bb8be501e649bc8f486632a3614fc47fc01b0ae51f76291887a8ed31da43ee48ef9c52410c8d19022917b110c61448b98aee1cd242bce3f2072468c82c48298832106c040847886b7172c384431182560d6c18888290a9a106420d886312e2139c45a85ff129211dc3ea90b9107e31bca0b93a1180a4e8c16680db026a1944355892b28a623ba414c35b06220b4409588090832106c437893f09ea17fc49b431190ce22e418888bd10ce215c4a183cf0d1e106420d85ff08ee1f6c41483750dcd22f643388b910ae04ac4be897707ba230415d89209173106420e88b890cf04ac40448638afa25348ab952290af0d6c3f4c19125410d6e1ad88670fd1202627384eb10dd1fa6168885086b7202409587e906b6225c4ca88090aee) (ReplayFast.packedGroup 6 0x227e22995349107128437890e30c864efa43dcf8b03f2200a0aec89f02b9219e06a8e9885db50543528cf7025e1604176415d82ba2b1c43381cf046221ec1ed88c11776220ca3f88b517290576433840302ee08c437881cf17ca03cc441887b07b609441d9891f02ba0a7a433c867039d232625384c2918f54b401248b3818e0092455c2710f9d22a69e7864890a313e442848978c7e18e4153489597761ad45ca488587fa4e5243dc2c910f5220e16882cf160121fe57b86b516291a261a18689280121ee1688b2c90cf0af41688b568b9b17348dd45298de6220c29447f78eda42d2195c32b15b51f8e5e586b5174116260e48588846308c40e788950462073c0d48ad910ce2f3c3fb82cf16264b843f148678e52057c118886690eb228c400486f886e3ae2427c6f5228d04ae37a88828097012c0ee405d82560172349c12b0d25002609580088e7304ac39c458b8256162a398c12b0e6108c644f82308b4701ac16542318462168c4274809a5b205622d1c5a310f6202443f81a9039e31f41428c3710de21d43e6837f059e2a5c61d8b1490ff06a40e78c7d0e5230dc437891110eb2a8461d8b3e90df30dc4378c3b287e2e32437d43f1565202643d85a30352073c40485a3039e21ec0d48875049a457c32c865f1902168c0e7887b035221d437984a110fe06e45ec843f10dd21fe69d815b11ce35c465684ed25b521d63948809986e202461d8874897f18bc25f45a3839e21ec43f81a9112e0a1445590f3110a50fc3b68775107a319c0e387db18fa168a43fc1cf10f621fc45448aba8de2f2a454d46f16c9225ea378ad490f706a40e78a4110f62a246a18a67116a29c4970889690f721ec0e74897859e293a43dc72902be21ea427c231035a073c1188a79112e05dca378bb3120603cc5f2926f23d2115463e8b2d109e029c06580c510b2009431281171d72496c21b86f51161213ea378bb32256120c16547718aa61dc2118c1ab04611ac60838e548463225c0e7823109421ac42a99165186610d412681890a2e1cb433288a28d6312840ba801b0ae61ac40668c970a1244aa118c1a7112e2b1c1188553112e073c5d9862f0b061cb486086b10cca2ecc275817507b2094460788a3231e41e46a590f904f219c4078884f20e1228e79f84f9101d08c65d9862f039e13ac5d680810bfe08c44538bbb0e5a22d471a907f172a228c04948a78b02057a118c58320ce419439682312555228ea3f864a8dab173406986d525e11ac61648b2c875f0ffc0d186b1029e15bc1d79322913f0b440e7489790fe2d5a44ac2d117711ac60a786b109524c8a444c0cd02fd22166479321167121fe15e81ce90f70af453347599a8e1d6243ac2bd16d921be30a8eb890cf073c15e8b6a90bb0d8469641f386f207ca404c2bd15551fde56c8d4316d51f8e45a8ba48b4722d4593432b8d6a2af2194c88b2a421f0a176d0cf0a390a361ed801e839f073c4e0832b14360a341638328851b0bb4517832b143628c41f3828d0aaa073c4e081a713561cd450285a306ea505431286a5131604744a987b70fc2157c2c0851d0a3210a42e384f909ee1f8c5148c150972279c273863914460a9c21e84530feb1f2494447e38d4a0f5c40b87dd8f9223f22d1c1cf13820a3451882ed145e069c4d5832b14360f9c2aa87350ffe2812176ca3105da168c4d547198f6e2fca2d1c28d0656286c16389e7077a0f9c2aa8c730b462814415832513164d0c3478625023a029c658929d13aa0acc4fb45a386b20cac50d82c713ce31cc1b98361140a2754508839387a6072416e88e085db073c0d389c0851b073c4e0828d0352286c1768a310e4e06ec2d142ed839e27043ee81cf138206a450d85a3039e270414681a914360eec15d89f7080605dc12883db0de2254c1ba87b527fe20fc328938f0d6a03cc5f28a1111660aa2146c1cf13821f74517832b14360b1c4f382ed1462073c14689c085db0f9c16389e7039e2704176884318c21c644fb835f8ca2446a195c1cf035227020aec11502b90ca64f3828d9b461fd20aec07702b9073e1958a1b051a0ca41ed87f7039d0cae0e782ab06530a340e7832b065226aa195ca2f051a073c1958a1b05da0aec3db89f7059a19944ea947d17e62842195ca2f051a073c1e683fb0e523204355824d144617fc1768823222e1b92176c3c905d90ca63f1885c85db1db44198c93182e28a2146c9e7051a0b1c50d428d93ce073c15889f7050b1ca40af41f387960b7460087da839f0ca44fb8867039e286c19489f714620a343da8809140a0fcca3041cf9012281419489f714620fcc0b981f3145e0adc9d189d51086211442387a70efa31bc142828705da26ac0e78a1105ae0d7c35a832a839f1cac0e742ed879a28c437583c107260b5c508872b28b107ce4048a05065227dc518828d10620fcc375817307860adc9d1865719262754421884717ea28a43be813518de036c142839305aa0b5c1768a1113560fd41be8c0f019a325c1a6812703e60094436c6db273d202619489f71012219e15889e690130ca44fb8a31056e0aec32b89d514362fd409a880906fe0b741fa92ef111631540fa9290901304ec508432994620ca40d5880890bb06ac50d482985ba0dec5fe4773877a49fc3b98cca86530ca4404c8291435168e16389e6865326ac42e8a2f1012)) (q (ReplayFast.packedGroup 6 0x1c323c6c37517bd01760b983bb07ce1bac3c687b7119e15fc1dd857707ce1e349a188f913161ed405b810d217201740cc462384aa188a667c2710e49331e3b68308998b01340094be189ea2f82661c3db0efe18e44724c6d8afa0d8c0a386b926fe0e2c47c41b3836606d43d6401f87ae007a60dc91909c127de1e48c6c8e8f072486d89f70e8e306a5f8c70d0e490c0616e831a844754ec61f85c50e560f4437883f704a21f345528065044606ac1808897116222945f881f105d2003ca398a28997f15448ce4cbb8986209265ac3db0e1e5054a124cb387b618fc2df870e91c713544714ca187b63282658c4d52269328631f81cc91df09441fe88ee81d703cc0754c9f9ff23a1425990049937437418440f58de6473436480f4957b28441d38abc992b04d436488be992305d41ec86dc991b2dac47e880e9913303c36f937b004931fe09a88be98270f4c6094c7b827a317662e8c5698bf317c62b47458aae1d1255dc141027a2aea639c2d113c9318ea87941902b131861f794a88d7b2fb40a086bc98bf04841b8939698bb04849cb4c5b828204f455b4c558732105a197c361065d2c6658c940e98a70dec9774c4d87b6444261ec3d3198130de1bc9130986701fc9ad494185ba04bc67b939d06f62502617c141027a26e2610c2d70b29307e1b889fe983317ac3ac4c1784ae2f4a60ac3b71411304e0e49136875f278460e89a481d3303c1d7819d01de03a43e486df26f5303625a8dba8d7b1af49c64bfd8b3a26da5fcc2f913592fc68e288a512ce07e444b4be782823dda5f1c6b9158121761f2885c97c34f3c3bf4bdb86c24f325ebc3b9076e2772266c37f2855034e58884cd01a52f4e1fe91a4979f266405c89b2977341f43df494f86fe253a59fc0b529b92a8e31786331545130e3788b8d095205d456f845908b6130c59f4bb3a3ae3eba5d4c37117cd2e965d280b3016a294a5d2d3e9133d089e11389af017227aa2e4c3d90b91293e0268a4e945f128451749918db6264225dc54f0975159e1f58566897f15d425f494187ae2502137c0bd04dd2e5620a8218898f15a42634b0fa4262c3a50dc67914352e360ba913a8e031c048ae498f8782263a176c2ed0ffd14a60bb852892970fd44a54341868252aa5bac48323452db6034927c96d7094448f48938e5e224a169c3fd05a500e62db803890570eec41548f987ca2f4a0fdc80f03f51ec61b487b08b0b0f4c47c4205840a16125a6c3e307c22d324e0d14b138217ac0cd4b65826a02425abc2af16552d3e0a98090967f1b7c20d4b39821a0172596cee7050e3f7a593c0b913c11fde1e987f696330b4458c4b218c5e2d0258cc2bd05922c6258ac2c916552c4e7cc8901807a2402587d1d711f5090e1218fa7048d2c1635a89a287f3054c36483f8954b009c552952a96031ad44f747f790661fda57cc5e70a852bde621908c95cb291c9ef808a8fef4dcc3fb4adf8dee4fda4e0c4511d8a270256ed133182609e256dc4790c112706228914b251227022e4cc97019a17222e9c6f115b61562144c67720fd018e8418f6f1d3241dc7ef8fb327f2174c144806295b7088c44b4ad98c32178c3334abd8b8a0c6a559cf1f1ede058c71a4a4184aa3cca380c3fb0e0124c6a3c81090202372a358c9310d62290201bc037101616d24b3c251079a259a555c027026e2a963128ae895431b3c22c8544952f13d410f9114952b1bcc2b944e989ea145a0a8c1a3029613a4254815094f316f4a204a73893212542e0918081fb3b4c07e8e0694e3072c91a4a5189ea4f7c523808c949f4ac4289870e948f01ac03793648d8713ec361489d916606240a6c14d11391b0e36180ce843f087c28c4a43a3e2336c52145498a9213ec8e04967a20a259c13c4a43a8e2055a520c9311dcd28d637a863b17fd28c622c8cbe945f18ec68348db91b63d42514c251079a4dd48824a238b1a3b0a3abc757143719b433b90728f1705e43c54a11a02a09ea502c61b09c127de0e48ddd21b5279e66d9278815702ac5fb49d593aa372c0818e5493ab03f407c8dc0842337e41088e2a93834f2c33349aba39601c422d85488b9309dc64f827d84fa172413b4997909e18ea4cac56f24e6006a4c8c0251166029237ed33b0dfa15124c7c2d7024252524c4d12f2941197e32f8302930f257440749838be2179424c497d8252501248ec6a7123925de27a854300f248124bac5e70a9125c6364835292d7110406584d29177094445d4967808e46ea4b2c43d0925258e02192b08cd341dc334907e92bf1f24062495d82f24eea489c4a109ba2f6413840c59226031401246dd8de6094436e495787ca51824a1c943192d25561ba94c892a70594808494d80e244824a1c175019a1284612493786ea0da449b493f82aa0534012493786e22dc2320c36915e50d5e16e83568c77190431d82a69227244c0124931820203e474c492f9e3e3dbc0b29004925b1b6c03248d7a04a218446b901882a3054437786db014924ae3e484fd124f20042a249219d524b8c28a4799a7961e6248ec43f0a29244e36d90ec91fb094447e4901807e2c42063c0c7039609ea47ec3d9242922ce06088b291df0b8c03248ed84ee09ec2de8fec91c30574395823091b7058c78348d583560572469ce9101f23b8a436c12710da1b7a468d35f1d71233621a85530929) (q (ReplayFast.packedGroup 6 0xf2469c819880bb0aec02e41998afe1bac0cc4d419efa39140b18f2498bb11a471b447588ea3502320c3750c810c061e9830097e30c6c16e838491af3f547f385251e8521862008bf08b37317446b88610b3534e62bf94c0958f2b1c45b8aca930f1ae44c34cf58aa644ca56acabb02762b5266cc6450d4e171c28e4cc18b961c3a62ec8d718ba11c42318e2298bb385c235901c977742ac85186752105246e1b894c2860f15f442e40119236153427a877f17c22a540d68011060d2e5e1ba8a618d66297a3a2c1410e89297e1f38cd88e8b1d142aa8c5c94b31ca48b14a578d2a1eca43dc3fd10f523e6395882c8f670ef44c688f90f661eda529c19110e1225644a8b97177528de33c9080833305c43178198933b069c3f448a9a82a13d456f8d0511510cfe2a6833e8fd31fa451b81a914b20b444ce47e9933a1fa452c8a5714c21ca415e815f14a520be2a8882e94af295c9b8890714bd295e3f48a5914b633042c088b5133a295c6a1808109da294c71a92e1012533063f48a59116a295c52d85ff133a350c0408a5325c2024c3088e3698ff12848f48b0f09c1234646892c89823546497691e897ef16349f24bef9e4a3df40b2901296432fbc7a54ad780fa1094235847120412a8e11380b1150d297659086331aad18c652e863115092a7e5518a9f0c622b5a5decc3f03812dae0bc880f001600d259cc027050319dc6cb4035806a30441d6839b004e18941404a1b875602f418947b38aaa4de23abd07d0df51a7625f87b328d106ce317874a83330f244b9874b10b220c401890b90366065c59c81988c17286c3ab86730cf6426a1e2c60b230244fa1cbc39724c9075e37883d719820ffc0bb82dd282a1a94098861d28360c6c17e83d7282a1a9409881d7127a1a7432441f987fa1b2c0fc43bf878a0efa47ac3f30afe0c2c4218779180a065c3558c7e860f186c183482f8afe20ba450c6a5149d1dde2a9851c843b087410d8bf68397072ca3e88a116d60f6447a41cba9160ff40e583d904a205d442788fd16d6026ca3e81ed04060c7c6d581ab0e5a1ddc0a7807102b20b8c26d88b1076607342e38d731ab234e467a846323051dde0f683fd18a6072c0d58dab0462069c6d68d6305a22dac06d8d61177a2b2c5db94690eee06526b0d47d0ca251fc6b08ac528d243bc31a4d6385a2358a6d6cdaf1b5a2824a3f89b69b5f362c50f4dad90d62bd44e24dab83962dac078889c83972dac0e588f5879a03cc0d641cba8fa2dac0f682510136336ca3991bb238623d40e5925d0b7a0912450c2512922439a18cc3710e89074635382dd06f607446888319076a22826d4c5bd24b91bde37a86f7054d369e1ca8e729b4301bc22f4d9f910e44ca6cec4d724cd310e21a93e71a0d07160e28a9895ef2bdc34788051886423a674cce91b3a419423890309b3b11d4a8240fd81fa04040848dc29b330f6436d88b304ed365615d89f88e371acc1f9871a9b270f9c9bb46ffa56a1bfa686c6b31a193646318862f1655363e1c78d8d9042208c41f879d27261c5a6c5d3711375361e9248a0a9b0b531c4dd4d8394262fac5074d818cca10148ba4905a55619944824a2f98b605724cbc251079a4414a958996913f1284095889f145d35fe5c688d4920b1a244824d798bd20d4a6b7d4cf165535b6a8c92789ad301ac0ac4b978d661ae45cb4d63955e4dc45be4d6195ea4dc45644d47819e1682527c519149e145254bd16928f5225638888948d7b15ec35e45d387b2174a344cb470d11075e35381d691df05e447748bb82ee22ea14ec3d9031d018e14e80628f771eec888454f8a9e2a5a495c1771255174e0ba85d28d130e9c344486d981e21b2298c5310e3d06960bb81a48a6f53f47d942658a6e099473845378a6e3ee2039c0731a8d1aa62e286a89abf087410d8e2a9aaf18c45e648c78186231a6aacf3f161e4a2240ad4e71029354e3128d1a89a7459426987052a7d35461138a2c9a9b26bc4d08af513492f8e3598be29a971ad43724d4982f213e46944b3f8c4a009c3424b2196422cf210acb3f042a2a7a6a3d287248a17a424c4c1782f6305a6a2c50d1a890ebe1d78a1895f70ff40fb835683f307e41ab497d89f225f24c3c6b315f5169e2508986853b169c14e41d78262075ca6a4d4598824b3a6a0c46b20a134fe71e8de10a4a3882689c2510b91236e46d8d129a7b3d9c29290429a6f08bc18a4d35a36e0a9a699c6050c0e0a9a698c6ab22f513361e584cc84af095c8764d2f89ea504a696c14729d92fbe5f78de084b7096c2714d298de64a5a5fccc1d17f1349e04d80249a4b16b49774d2382ea3412690c3cd28b1347e2cc94329a3712846834d158f2a162a46dc8db02d2059c77c4d139bce383c0b28dd48a57050435c852a9a230744a6b48958d662252686c6b9142934261b492b69a0b148c00d84bb89760242680cf2f0252045c28c4bcb887e132a5d1cbcb0d722e8a0a4c1491e5d33f601e91e299f3148c0ae4cf3a13e37da677c6950dc6208441187f110665042675c1b70541133e25084cf23a644aa674cecb1c51339e03c815899c7058c78d4ce19e7e146a66fc5eb054d2076199864e8e6318fc350887c8d331cc440e86988e8b04840b5874518b9337637087168e8b1d143b0469d8d4a04c42208e468a971a742a5435b86b63ae266bc6370c7a) (ReplayFast.packedGroup 6 0x518466583591402161443140bf99220b542028969144a1edc3ce883317d6288464b80cd023a0dd467b8a010d2a529a04cc41d028e00c4512857913c626f412882cd13a2215450090db0392029c10590b280630a0c0cb817708060b444f18a27034e1bcc1468147219a28940b886e9287e280414c886510c60b541f089790f6a1edc3d6876d1066237c9828beb18ce00c404c8627049e02fa1c9c37b0725108614c886285e723449648c1124dd065e166819705a227420cbc19710520bca1afc177227613d42a688bf094a145c22086ee85e7051c17982d12202240c4de42f3884230ec3b587b510620b44163917d144a278c1ac88df260a430c05382f306bd10863c2910105a20b1c8be89e307b6190ca3f825104f207249d8435f8e8e28020cbc3e7032e108443183630d6a20a40a383bb17e6297c3da8555107e0b449a183e90e2a26f44d3835f13e520a60d38197141910860cb91010842051c0d38a0c8843065c5068409194a528c0ae4197916a218c880947f0afe0f9c1fe882903da228421087b5217220fca2e8197180a0e9c8fe48a186da0b1c58e4691986e056c36892db1f0d16267948f2b0db23c92210c90b28da0ee458e43df96522ddc1ed88a086df4dc45c042c186de0acc16084ad057213d42a68c270ed60f7a1b7c2b3058212b42108a25057223d41b744219a860acc1608421166a51bc1b7442185660b042568b97057213d42a68c270ed61a442c4842106dd1a461e684ad0b3a0de4995913116c204bc99081468b132d1497082cf15dd0f7e256872b0ffe06ac0a3857718ae2c745008223057a2d1215cd3710462073c1ef82231a862d7a159cb97058220343da8589056651b46a18a16856720343b582b913c6280450b82b313a223dc08e812f0612051a15cc19101ba4d2435586b302ba15344bb82b916ee2ca40d6889d19ed16262c4910116a516260c882c1003628f42c482d116ee2ca434882988b130c7c4f18a010b12285a51ec80d0f6a28f4a368a16947b0b0440687b528da2ca4406876b0842051c0ba801b26e2057427a85730a9a0bac128947f181e0f6449092ff098d20362bf83f3217220fca0b87172a6204d435588bf02b90b064068779282e04d4421857f07e654c438b93a10d561ad432888bf10c605740e7900d16be0b0448a8b06901b20343b68c1d028e20cc17c8a3d0efa211c2bf83f32a621c5c46a86ab197528f651281ab058a2eba406c76d183a051c41982f9058e12b440681ab175d203600d9417026a4dc48f68863101a0f740ba88d509ea153436585731192293a406c8bf11a91fb606e83ef19aa064c118813b22c6218a2c4c86300360a640ba814704a230f495143dfa6e22cca1b7c1ab028d01fe03f836f176101fe51e8147178e01fc5c2812107820dc40d48ad3027a530c5d48cd1071a1d8c5e4879d101a54ea03fc07f03522b4a03fca27147a051c5e3813d0b122c2c049837700fe30cc3b0876321721db465b8cb9032a0f7c1c4886301b61fb416e8379178637649d291e88b1304f42be8a4b099a2d8c66a87790eda16243ff8bc88b1313345b183ef06fe323c9148b37023a1622525c37f0e562f2463e8b3701ce1fdc8cd8b62947b0dbc0d58bb086df0b445134215842a2f3c4df436586de0d945b849a795ae366a0a3c147169628f20a3ca5b14ea269c0a38a8107a21cac5c88a83116a0b3c43194591495296e5c88a83116a218c15d82c7059a299455c8a5a8fb31bc42a684f50d4a50542918fc2828f29bc53a8147035228f20a3ca6f14ea064453e8a7f0fb2218c9248a831902457c2f58729028e006c0ad8cad134e2e6c75a94071a76136447347d994fa29fc5378a7517322a0c64086ab0fb229ac2be813d06e233ba3ecca6f0fb229d25cdc0dd050a29925ccca7d26e229fa53ec9a714fa0b243f44a7d94de29d45a58b911506269c51e8d4314ca0fdc00d923114fa128445a886303ee00d489d4a7d947a269c6a18a6514de29d41fb8251224e20c400d8a7d154a51a4535894b172f22d44314b9194de29d44d38285057a29925a5ca6f035229d2591c57b172d2ae6a3f8a4a94df0b444d34a0d85a226f2431ca0d10c60b2459148639a3e2e444318b9d0e56283440d8223057a2d2a431cd1f1722218c0d58a6e90c70f245068863286a2e62431cdb11696347c5c88863173e1ca46d78ab9141a226c3bc8cd5105a2e6a6d8cd1f1722218c1428b9e90c736bc4318ab89b5f347c0d48b909a3f0b445064ceb8cf6428262ed447088530de61b9361178d30de35986b9173d2e861e58c3695ab2f9409a831884971a94a6a41e1a206263a0b9c3eb02e61eb412581e08cb7101432d8cea88eb3ac423a8c5d1c4128de089866d146d2aee56a8abb174130e62c88c389a1f347c94848038dee200a39fc6510e7d2a8e12e8aa31aa12b5e12e8ad71a1e02c453e48bd977622f26d6c5db257d35be2a685449ac302d46b780b114ed2eee614804d21792b5e05a8d0e86270dfc18945278a4e3584416442595ae109470e84631c4d19a65dd86690cd619bc8504daba4f23e924a9cf7912a63c826b9cf351f36059c6f64d67a75a2ec26b1cff31ff6119c7034d618b02359a6acc54d104a52b49b24d5787b2450205ac0b3016a1fa269cc1892a5a049255ec3d304f62af413b48f786f623da39fc73f18cd09fe8c7827e8333)))) (q (q (ReplayFast.packedGroup 6 0x2f945a9407f835204dc03f82ab0502289c9b880f791f2073a03fc1372a760aac61f872b029a0a0404c869b01ee206c44b807f0a9a116441293650d9647c43278c5d09d103de140813701ee0abc1558d43166d03de09b82ab029a0a0404c814702e603dc0908b8505822dfa07bc0f70132051c0c183bf16ba088c598407f8132051c03f83f305822dfc5df82b98242246a0b9c13705561cac0a6828101ee02640a3881b11f201fc1f9817302420dba0b9c099028e0efc58e891b166504de0a6828101ee02640a382c3078250f462b812106e2156c2bb81811782029c17d83bf166a0f3415c8b6107ee0944882813704ee06fc13582d505ee1e6c3d081730ece218c25f8997225a356215cc2fb01ee02640a382c3287a0dc4090828107de530c5e282b910590bee07b8099028e0b0ca1e8a24858705345008099028e03dc0a68b8311be0a040588b1d05861ca45c28d4321e62d12161c14d0132051c07b8b8311be4c845bf80a70502160c2a68b81027a2f64895850126e22e140dc8d2902b632b215cc7291a862f220a6c2b90502108c1bc83f501ee02640a3872900360b0c98288df03e60474053807f174205342a684f5265634bc5138a51026e323c165894b166e534436d42c38e561ca45e49371178a153417d8bc11a5e0b0a17dc7290e560b045e442c38e561ca45e49371178a13d42a6801b123a28946a18b6101ce169c937929721f6051215cc28101ee02640a388630572047498282c30e521cac17d42c38132051c07b82b9023a4c1443187ff058613343bd8765105a15c45e242c3905a02640a380f70572047498287ff10c60a045e491ed0efa211c1f5838f17890ae6140886307d60ae4161807f05fa1ffc1188cb90efa211c1c7d37700fd0bf6431872b249208c2161c2b90502218c1f580f70132051c85e854d09ea1a9417d857911be27dc05387790276064c2a6886305022944a8f82c285f722d45e442c3916a289a15cc729057242f435387008573320439486f30796486434f82e10d0e0c6c18b851b0c1e0dfc8998c4105722ce492d42b999021a1ca958d2885030a0456880f70132051ca1e8ab10796237c05382b915520fdc4de8c7d153a039c12891052a560bf413b42b9857a26f2140c72b05021ffc55842818e5603dc04c81470782315c090857703022b3440d82c3153903de15c80f703520a0455840f781ee0aac15c876b107e42e41408b85282e301444081350d5622fc5c04281909a03de15c8775107a1dac41f8099028e06a41408729071e0bec07b8b850fce2cdc20a80e7144e0af45b142fb8132051c63386250792430c00d8ab10d3a1f9c54e896b09423ae496482fb07960fdc1288fa901ce203c13c837f053e070c8f442fb8e522b4c554934b0f9e487c32b83e917662b3c38a88630a9a0de4402428183521dac85c82fb05021336568815f16c21fb4512428185f606a43ba883d099a02640a38c670c4a32048af85eb0de625cc56685831d721ff41409298899b1dd441e8099028e430c17d8c810d561dac3f890b9099a08c409e857d296e065429780db088a057c8f4897316b9133634782fb0ede1d9452c90bd10c604741b4813b02d50bee17d882d00fd0bee3ba883d0132051c1c790c30d1e06a415c876f0eca03dc5588627217a04744de8691099a0dfc17d8aa9055e2a72348d3691525189e0d482b9071e03dc55884230d2103de15c876b21721db404c8147110223d407b8b80871f2f240d482b90eda2e0c07b8ad085f70724a8842c3816226f215cc6270ede1e7c3b28099028e1e1425f953b0d1e0ae44c788628573189c3b787650f0a12fc155807f0e7a54ec34781a9071e0fcc1fa86eb0132051c1e0879f0ed642e40b8812106e2220417d839119e60df461d8b0705860ae21c7c38f159d1e163ba883d013243840a344bf8132051c5e28ba9027a12fa313c775107a1dac41f90b90132051c41687290e5643845e4862710c606a45688c6f180a4e849d180db0d5619445b091c5122a2cd41618b088c4f42e4313469d959a324c5684627a3da12fe0d48ad0880751cca4140f7916a03da04cc1ab0062026400d894305672ca41648a16851f128433292ab258213840788bdc849f0a645bb420b85ae04ec14740998356026207bc7db10c50266018809916a60af40188a16813300c404c8a16817f13d48c7409982ea02fc10580990062069c561824f04a2006c2c082b3080603dc5bb829910c604ec25f86510cca2fd45d844bf8062138c22d807b04620aa49248405176103de0188bab175e15d41e1946910721f9407b80310ca219940ec8bb081ef13ac2708f3f09c612748c7806f097e3b9407b8e2c88070acc04c803117562ebc12783d908062ddc313886d031d189e00d80a711661a7424e895d09be4bb42704403817e02641278c8504a2006c69c8d5721822932159c0bf013200c45d58baf034e2b0c1278c8507b2006c06d80f10dbe063c05388b305662ddc8608fa8856751a434e8831093a42e44ae81950461093e01882c91651026605f80310131082e05f803104160266393872b01322ec2105c1ab00622eac3178bae817f00c40d58a17017e065e15e8b52817f00c40d580bf02be2ec205fc1ab006202660d38ac300620acc5d54031a2020b1c1688197144e00c44de8405013225a437983e5218e28941de80bf1216) (q (ReplayFast.packedGroup 6 0x11862bd8a60810b118404244ef88c213ba217c461085d112e230844a88f71184903403188f600c223ec47d006111ce239803089db13b4018447188e200c2237c46f006110ae215803088db11b4018446b88d600c2234c4690061119e233803088cb1194018446388c600c2223c447006114263018030891b17fc018444d87522412052c0a520a1089e113852c88630db452b43998c4a2ef21b9c70d1a8d0c4e1e5831286d70ea434443498dee11321a3c05f1b590d0e1ce8a1a854b17b4457429d8aa21232137c6f7163d095e37b88e684030dcc1b5836115d5077e601864e838705741558230831b23840ae93a70461033e2a68186814b3dc4292908e814709441e683f7076502060408030809f080488980a3017a013c3978d9f0bea01ec44985cf014a182c27085690c360a9c17284a9004a033c8e3834911d609ac0ef40cf85ca173c02780cf236e144c0ef9301068e09aa052c5cf009e02f43978d9f08fe160c10081c3045a17d444980a5054e4cb438e84d522d22bda052c0a5009e02f43978d9f0c32346a052c5cf009e02f43978d9f08fe080488980a3038608b42fa807b1126095c310861f2796452427c8025014a2bdc05e826f0686063406a4257854e13dc95e4201814602f4027872f0b9e238c05e85cf009e1cbc6cf80a30a12095c23f8893040209cc36a420181464ff42e7804f017a1cbc0518509038608b42fa807b004a13e42b9861b054e0a941ca94eb040210c40ef81ad024e0a72152d119054a30b41cc843084af1cbc03d84c904ae009434284ff11f649ba284c0bd0b9e013c449872f0146238c30544a5940e282447a89a0814702f4027872f0a1202f4027872f1b3e11fc0e1822d0b9e17d42268167017a013c39792b30e5e01ec0128c51014644ea0b3c1670949142628488008207040ca74452f8a360424a7c416782ce2c82296caa31679146ea7a94fa89cf367422f433b8bc6160419d8c06850333b414093531c9d0b1616294fe89cb0dd460f44d186ea2862266c06709a110962c08f930ab20cec37892eb0aa6143434d861b0062035c2f385e309c6192460792c70849075e0188939070e024c0eb44bf86ea05b2252c8791641126634d8ce4892f17d42f4817288eb33a424d803088bb3d9c3398f74849704c412544218a0620021f4c4e700610f7e27c899325110efe6aa88b11e7d059e0b281671ba50e3e11e861086df21dc01842f788ba0bdc271435f82b6236a17ecfaf128e182217dc4f90a350bde2f1817285d74ac46608442858734340e742c189f224ea159cc5702424172081c109020639fa157c3770c810a0607f80fb1b6d075e6b193b91c0611ac7f84083810600c20c3c49908ea00c20c1c685256105ce24b859b006105365ea8bea828f14bc2ae852c826f15f438d4099881a104c1d9407f8af20f243b6883313ee061c633856926dd00c609b8099028e01fc018814d175e0f24a1a803100fe285a09bc07f00622eac018807f029a2ebc09b8bb10132051c0b98775107a319c3128eb90a5206b20b9c03100fe02640a3814d175e04dc5d885790792061c053912b0a52060a0a6c03100fe04dc5d88727030606ec1594137806201fc3888a17029a1a3c09b8b7702e6075ca0a82811a02205c1578b5318fe350c3e48ac2855f01fc1408099120606b2140c07f0062285c04c814705022ca4058813716ee075c1eb941502e6053434787111756293c2d780d509d613d427b86cd175a1acc74b4281806201fc09b8b7703ae505400d8173142e09744a483df0c7218fc5d585690ada13d427c84f7057a0a9c1608b530cc62b0c5f280f305324e1427241d780fe075c388872c83af05cc2c141978a02328a0b9c03100fe02640a381d7175e05cc0cb889b1085065e03f8031032e2ca42a68bad26e22b0c0bb801b0af604dc5bb937724fe108487f41d780fe00c409b8ca716ed065e03f8031013204dc5bb8a17028e31f46538bae826f0534347803100fe285c04c8147032e15345d686950af61acc18c8baf026a04f456185810e160f6c59482af026d065e0c1817700fe00c40eb8baf0de20bac0a6868f0132065c27a8bbb1a0a293c63b892b072a068a0cbc07f0062060c04c8147142e2eb42bd86b315aa065a0ebc695029b01fc018814d175e1bc4388818302ee075c2a684f50ae60a0417b8d6705862dda17bc4f50a9a1a941eb94151852131452742c38306075c018807f0a9a05dc0a68baf0de213d42b9828110c602640a381e10aaa0fb466e428182a62b8c26b9364849f0f04090822b86e21acc2bd8d8e83af01fc0188bad0d6615ec04c814703ae2ddc1e0812106e2363a0ebc07f006205345d783d70d4a08ac5d686b30306285c38890970da241ac0a481d709d61f745d5422b80fe00c45d68581006201fc0a68baf0d6615ec04c81470ffe2ddc1e0812106e23634371418380fe02640d6414d83060534018807f142e02640a3801b218620c41278bad09ea3e8c076880d16520474561835f217a145c0bb844122921e64252822b0dde4d92127c099028e01fc8618831107e006c2bc83c90062285c37f88c5243e218c5618b5302ee3e8ca1f824f1651060e03f8031142e02640a3854d175a4e640768fa3287e45fc1bb811d16522ddc47b8afc82e700c404c807f142e2eaca378146829b00c404c807f142e224496b8146826f) (ReplayFast.packedGroup 6 0x160c3969153011e2c644d58a78800b006c2e18fb3085616f42df858d02fa05d401080811c5a187c7188df91b7216d43c3875f000a06246e8400585ea048c002810d241e377c7178cb12a3500862e085bf11be05d400d85c30b8216f42df858d0b22069c010862f1fb638b4772820f1032079483c90670bbe0c7c29986d3022500864e18a1d18520634010878d10d6532c08e8a3f140d006611f81cd0b8216fc303837f003229e40d584ad0583336c074cc291069006625685c30b8216f42df81ab01aa14dc98f8081073227a400c89dc818f170c0e68fb30c0e10ac2568235047e16f41018929096e241406385b501aa1e0423c87bd0382020470f8df9057a3122063c2030c0e073411f82350b863ecc12e88730f021ef42de84ad125212dc4828ae90b7e031c66d83d904f206aca8a892b17fe0e0c074831f123a387c821891509b248cc2828f5f02c63c42063c607039a08fc2e185bd125212dc48285bf0b82100c0638d9901820b02201c2030c0e073411f82350b863ecc12e88730f021ef44958cb30b7a2ffc2568929096e241457485bf0b821cbc2c7858d0b2251cc36d893b2972100c05188650cce1ca40d4862f267a2cb45a446dba8e628fc85981310db524ee49d8e1f1bf2488c18f8382927712dc48284ad08060204432862f140d24ae4958e1f1bf24494717492b88ce205c1078fd290cb219417a84671ba124a682384671c59247623392231bf1245676e81e51fa524166dc84671d15239e34a8bb891c71c9c38448df98522462462c471114339242c08e38912731cc59541ff8d662e8a0e6c8c50df2181c1f484ed0b8216f42df85f90b1e16342c888a1112606ac4d48c29046207341428c81035227d436989bf07de0df415c8a03079607fa0e6c5bd0b1e16342c88a2d0d9a1acc0898399079a07343338a3691270fa427686f9112630a411888e3034e237c4df48e3935215e44718a0306da1a5433c875691c726a41de81ad06ea2c8c1638a2d18e6368c1c98a0f169a1ae412f48df961a30a40ae48c58c0e0fa427685c10b7a16fc462953b1d7228aa462c60707d213b42e085bd112622845158cb3115f0b1c4f248a18b8216f475c48939d722862227c44f0bc237e42338fce9123136c0b948818d4a319243fc48d1ae921e65f8838690ef356c33d8d7490db2154707900508d619ec7ff92432025219678882f52095218e432886308e211bc70548659fe6381c239900290c719ec7fb48559c1e3fe4238900490733da42388f588a13020c2848e2a90530fa424685ff1037160483b481788ce11c4824416d86ee020c0b648099c7211ac8294805900a118c2358e1c900b389c23890208e5f1cbc8258e3108ce40aa3fec47120651fb6955872c8fcf3ecc9fd803b1c251cbe397901f08d6386a397c4710e5d1c864c3887e8c631fa431986308abb157439047e588fe143c62e845e8fbb0eec1dc87e88fa3419c8238eeb1ed51f0e74d9089096a41923d6ce29181a38e23d0d03920de11c471f479d92b24a9c3e141ff85ba34440ff4799891a1b923c9c1c9157917de2fb87468f0b38d4233904e828b54040a2435b8e4e2fa466b835b03711c8e33c8cea8b93136c953875a86cb1c1465142cf894249cc2a8840f1252160a112c1172519040e327898c81d7006c14c4073859e1bfc039810305a22c0c3718251117632d431f80ea82071bfc0bb807305a21b8c081943f28de2bb42e482990ee2006a081c1a7059e2922078cd3d20d901ce37f807327c6094437140738dc606b415783850f320f64078810100e64a042a980691da903c60d683d904a20abc1c287990f2603c4940810306ca47fc112815b0aa24002039c7850f32154c039879d01361b8c3918435019612548d4858700ea28d401284f9252d1c8e37f86e304a21e642a987850f3a026c12680f301e2360492a81ad0e5a059c664872302c11e7e0c481668f3b0abc081479b9b3a24623ccc09301020abc1c284ed1c0d17261678afe86cb1724066810286bb0d94579835d15d91b5616886d48f271e1476980f91cfe06b40c492e52002160449741d381aa09440e94785870a0abc07e4775a26e0e5488c4161a17a058428c476ba05a41342338e328e5f38942318e308e470f6c38294248e371c3497693088e1b47a498384de8e030af453146ff85a214b2371c2cf05920b4457046d5859e2a4235bc5cf24dd1a7e037927c899b1784266469d8312100a348d19309dd1a260d3830b0fd117ee2fd86b70dc9193e40687b48c830ddc30885090106382a313cf4b1ffa1494807462191a23ae423f91e88c3f12cc25b8e2c8c1f4dc411846039806546440445ef83561fa22eac5ed2a3516865c385a08823061c286817283ff1c3469a4095a0de124c83281870c0202547ec85ef0cee419c30c81ff259a16a48e841ffa0ca356c6ae906d22861b6411981ff082241aa04ad04320ca175403386212086019c2499065012a3ecc2d886030f0241bc33b931120ce3a442e389290992497483687050c1d0256837904320ca061c33b9067125241b430f80950c1d187e836806720ca1754800861f235d188614181e783ce187e3c987d10895183e36c906a8c0745dc2f0844a8bff0fa424690648b9f17047d7459b8d02337a2b8ca3b01662b122aecc190e45156e44b827a8a5b14b44e782b713e114b616782bd15cd))) (q (ReplayFast.packedGroup 6 0x279414c8205857627d20b4c2c713ca15e41e4814107c21ae44468cd1064a4d0c12f868f023a1894053860118ea274a00cc6b313b100567ff80151c4e05a482c8f150a1e201482740159ffe0f5c00a8f1502ca3d94035917124f201040218e8f1f6240842dd8c4b0f121f1c82784b30031005682c8093007e4a1428792c7002a01b48108ee124aa3f5c7478fff07f2416c827823d096608147d843f988de413a1ebc2030106024c71343ad86fe17da1ccc399026e278406c81cf06ea0eb44f58727299627a41eb89b3131a1edc419830b19261fa469189e487af069c1fc86890fd21c644ef43ad826e27841ba83ad13660f5c08189e887af0eb44d9813713c20dd406c81cf101a1ed41fd890a875b04dc4f080d9039e0eb44f483e707ad0fee5eb84190fb90f5e37881770a9a148c45489e513ba22e44ce43ad826e27841f3837501b2073c1de840b0d121eda1ccc0d905eb20b40e742d38c9e51b209bc0d9039e04dc47c89e8826f03640e782f50a9a04dc4f581d18e52160a09bc1ab11ea1fa206cc0d913c206a406c89e1026e27740e887290a3e26cc09e836d05a63de21b6c72907f6154c24682d31efa0c4618880050c210b4e211815a83a327ac0e893711365074606c81a913c103661b689e901b22c344d940d987320db406c89dd13d2069c3f483750af20eb441d883d0e821d0c5f982bb059a277c4ed89c705a607b40e886c10d8e196a1d6c7e913d2430c633868f0c4a07041d6813511a21d6a1d6c7e919a2047448b851f05e50db606c89dd07ae0db44ef8951073327ac6c988470efa0e64a9189b28733069c65287e886db03644ee8c6d13660d744f58d9310921d0c1b68bf30fd10db663681a713650d76203801e81b30edc06c81a71f4226ca19dc3e1184103661b687e901b2277c35c8744826f0dc419d835d13d20aac0d489eb026e26ca1aec37106760d744f581ab190234c43f4435d86e24e642f7433b8d1e1a54a9d89e885eb06a44d940d98fd20db40908ca5287e2f7c4f589e913661c9c4b682f50aa60cec06c882913c90bd6a1f89e9194a248c4f542f187d6217a05cc9c70172266a160ca2b135a02e44f44279a9ca2722112d0131ff211947ff419ba22a066c27e84fb044a203c4d588d916221cb2131c5510b0506be93c81ae843701d40b9420f8c2200147d742018732192c08941cd8aa6143c280850d29c1071e420879c82b308041ae411f859a14b2086ccdb28e60562074c2c516ad0116016821b010900160228005039a40142e18005039a01142df953d0b8240bc2de907f1d72047c3848fb3021a03a40e3820f21fa3a62086c5bf0b7a170c0e68005008a170475c811f0e1229540868937057a072c1688b42841f03a4433411f8e1254448d6907f2a7a071a022c581008904364aa84e505ba497a022c10d0b7e16f400281cd0b8617043038045023e3ae447181c120cd047e12e86070b7e16f42e085c3039a001475c8fb30b1a30a428e85152002408c83582f1023e12c48ff92891b4a546ca8140459d723ecc107825d2002408c83582f11852147408f84b1008a47fc92a8189002a1c6a107c7291d723ecc0409067204638a4074949f1d21043608681cd0b7a1604833410d8b02043400281cd0b8617042de85bf0c0e16ac1018fb31d72083c396902320d600ec99c87890f8e30a428e8019035612c466d869d27c247fc38d420f8b7a170475c85c3039a3ecc23c8cb30e56035481180e91d21043600281cd200103a625b82671125031e3c2902e811f0e549924039980645c200cc03b0865001611a823f039a170c2e085bd0c0e080c7d987e7021a023c2da87810f7a45dc10780e90406181c2e081cd047e08d42e18fb3018e006408685bf0e5e1f9c2de808f0b6a1e043de9177041e1e243e384671e22001401c420f9c263f3c80c805924460c7c227851f1a761ae43b5410d818e00640e6823f0b8247cc0868e131e12058c7aa410d818e111400c81cd0b7a181c2c680e9021a338c3e8410d839a170c11f85c10fce3ecc2d582030b6a1e243e38005086503a606380190b86073411f8fb30b7a16fc7168e311ba2098c17a8005023d031e2e181cd047e17043f38fb3046a16f43038591040638a40108fd920ce16d43c087bd041e41a426d8ee303ca1bb418f85df20da47043d04021a04638a42339042803300642e181cd1f66080c11f85c10fce181c2de808f0b6a1e043de801b046a031c68e8e131f9e40641078c8700423b5c26c8504818f170c0e68fb3040608fc2e087e70c0e16f404785b50f121f1c2d580c70865023e49490268043205c81440198b8216f475c8607003600642e185bd0b7e0e6c1d68aab004e1c3c13c81c08033170c0e685c11f6608d41ac85bd0c0e080c3cd8fb509c212a404780210032409a047cfdb0cda3f72010c445023a17e401080310ed205ba010c0191dca41e410785db0f1e3efc8978e9510e601140c48c2a803319b42c09082800b181c25681cd0b8617042de85bf04063ecc0638019000a1e3c897887304ba14dca0c80e8803312b42e085bd0b7e11e43848cb301aa160425840058c0e031c00c8235000a161c01040058406181c0e68359047e08d40638019000a12b411a823f039a170c2e085bd0b7e181c2fc82c114f214dc1658b19038227a43f4873f0545008600d84db1232200429e879b0a7e) (q (ReplayFast.packedGroup 6 0x1e543a68c491bea39ec014808483d305740ad86d10c4d03260c392471049012e0ee81ab07060f6446081a704ba09fc064923908fe10ec1238ea9040e130c1c1893702ba056c36887210096401c2eb8fca819309fc0ee81ab070624dc1ec88c1034e097406485d10b1a179c2f88457048e05740ad85530097059c0259007040e35cc4c385b11e9e38347e5814103d1032613f81dd03560e0c1ec88c1034e0aa417580c911fa32142c18455197e00940ad86d10f3e439c44b870528f50d166868c2f1e9d0bae154849b04fd0aa62a9827f83ba06ac1c1893710ae07ec13f8adb10c509fe0fd8383126e179c43141fb87b2303c17541dd84fe07744778c8c83bb09fc47783fd02ea094403283d9055207740c788b300e21e420eec27f035623bc0ba825107fa0f6442781a7181e1cc40ee825124d207ea154cc0f04fe0f64477817504a20ff4427873103ba0aa40fdc1fb0ab50aa61de827f03560e1c1a9848111de05d412883fd07b2213c0c788b3068a4d8c154862b0b02291c95d434587b2063c3cf85810e16174c2f8841084ff09fc64b81ab039624e41c383d9031e03046ab8175075a0d1449f8970868b0f6413f818f02ea069c0d58d570182325c0e5838712720eb436e8345114e059c9b1844c868b0b8c7358ce7068a2fa48a985810cc229cc1928186875b09441fe884f0e5a345c1d982e307ae0eb46288790875b0ff41a988db0d9a4d8c1d643d7927e236c049855112a50f1e27683e902050a865b982a0877b06ac0d39268877300ec997427f82ea09441fe83d9109e09fc0e5947d0c2622c213fc12d04fd0eb62f582a884ff09fc1ec80cd06c50db62c0818686c709449ba90e684ff06ac1c3817504a20ff41ec884f034e49a413f8353069a0b8c48685eb06da09ec75494bb06c50db62f58f2724ba171c1b1cc292576057c366427f909606ac49c838706c6184413f850f10c509fe087884b0356069c934825104fe339c0c34363821e212c0d581a724d20ff4128855304fe31441b182a884ff0f640ba84f5124209fa1b1c1a719ce29ca1b0c48d03310c9630880050c110c2e34a907d22dd0c1e41a800b1e610c16724907f08d6417a17ac6a70b350b3e47e81ef00490ae6348844a84b3069c2a8845119a603bc079819d059e096475c92c911a201244af425989fa1512102c39917f2040a100c2d11b2907e60bd81f382f200920ecc1691af218220b4c611000a43da063c805018d04961e481030aee18bc649883b0e8204940ec81f3035205a40818577079218bc09281d903520ac41cc82b713620eb4a1f89b683e7040c2bb83c90c5e07646498831107e07cc1f6922483e706a44dc412582060f246498831107e1c443288657024a07cc0fc81cf05861b445f6820113de48b44dc41f9824a195c32881030792324c41d87410c5e15dc0be81a90e962164a6f89b5023a029c1e691c5220a09441fb8c5716d609dc4db90bd060a09aa0f9c1250cae040c1e48c9310761d0431781a902d305a44da419986e2239a0b4c17d0e96537c0908bfc824b0494081413b87da1c52092c3f30331040e0818a19024a28b43948169137e04ec2be82f4827705a44df82b91406040c50c81ab1352049451682ab14560f2c09d8a0f05ba29641bc81cf18021de4a5b828513e904ee15c8a03020628640928a2d035626a41558a2b02d226fc394831f027645843bc830b02b60db47bc412582d226fc0928a2b03e622d450741f38572280c0818a19035626a40b481f3137d049615c8a030206213450c4103881213440928103135205a44df83bb0812193c4854125945a049415c8a030802007c515810313520b1c4f28393059a274a092ca2d020626a415c8a0302d226fc50783630ace073c09288811455049608189a9077605a44df890b06161eda081c2b9140605d40b489bf06ea0c1c51688b5141e040c51586f1024a1ed448583b90649049615c8a0306ea0c1c516810314561bc40b489bf116a283c16e9371039e15fc1ea8175217220fca0b8c6f271e4e8409a80db0d5619442a58205182e2f4c57d825903f221ec09286a3234223a2081c169137e102408143078572280c1ea817502d226fc1838a0f12a228ac58681cf067f153407a42b9867e28640b489bf057226a41698a2d060e283c200896914562c342188c95039d0ae60b489bf067e28641f28c711456255c3da880d145a1c9c0be82b90022073a19fc169137e06ac4d48121287e28ac1558a2d07e6246c07b41698352069c50c89a902d2283c19f8a2d07ae28ac35788ae867f06a42688a1907ce05a450781a713520eec1b08a030e6a155452f86ab067e2bd40ae4361834e26a40d48a19077a06a450c81a713521344515857907ce0eec4c5882b023a1a3c85e8461046105a60d389a9035228640b48a2d06c228ac4bc87730f6e15ec18581ce86c30d8450181a9143205a451681a713520ef60bb86f1194a073c3ec913b09521a9427a854d26762eec3774361835228640b48a2d034e26a41b083e107761cd42aa86b514bd05a620383bd058e27941468a2b17e61edc185816903850ef64d483bd034e26fa1dec9a9060f0fe451583bd078e0c1c0e143c787f228ac204831f12aa04ec3d984310d1e0f1c50143f992d21014102416987f2283c1f0836118e205a450143f9961a26fc1ebd43f140605dc37982c7064b) (ReplayFast.packedGroup 6 0x41b21b1d05708d641b21afc67b20b50d261c3835707090d163969415070d0c7636182a6806716ec130803285fb424481c846f20dd0bae462906685cf3d742318f6e859f0f9c45b42b980fa2acc33d8d40855324e41c388628513223c3f24279a19e0354136827302e63bac29c9385278630f41c3422188d23d620f4cddf1bb611bc6f141af80ea139a078c2bb1391003e00782890b7a43dc412800f0512083c2c080f100423d041928a230e0a549a078c00f051216f487b85812586192432283db0e560f1c47082fd01e201a40ce81af0359003e0078705044207a40378a2308bd07a61108841001e1c142e282970b02006c43b84752266433c2839149100213540f482cb0eea091454682788443003c38282970b0221dc05f400f852e1604007858d0b8e11d40378c2908bd00ce259803283d32814326400f852e16040f484751e824ac445e9513001e002c97684e1078e314478b41e9878e01bc2c0801b03d20d542a08bdd0dfa49e402082210c960aa429e839b226e1f2a110c3550b0215040378bdd0dfa0104942801b0e562c4c0d681770a7a2b8c0d18221126e0e0c80042a98c8a497450241e9852e16045ba81e920da1b6483242978bce0c92144c58102b2258c1b642678b020aa42589133052e0db43e18267057211a414442678962010c74890671f66099c13d82cf07310aa61e382a9041e160439942a9878e0aa4081858102b2010c167d2c711a50ae674684691d350aa61e381030b0202047144297986a44cc2c087ad052e3a447d9906704ce09ec0408398852f202423584b51d190a2625a905285074b1c8f4402180420a0c70a84631c410a0e010846b08e2406a13fc2d1057626d2124c5490a890906a77832106463dda112c67b0cf242220fdd1d50cde19ac84441f382f607cc94b417b82f643920fbc1f1064a15a451841f1864a05a457c41e9a0d64234237903483bb4d9445f85f10691075e192816912e905660ac9023203611a4818415982b2410c232906482b3118c237905082371c8c1449076822b22c446e8a9681fb176415c40cf819e03f4719846f1c8503f6239847120e9033e81d867b20590336963803d16ea44aa045cd87143d01de31e886e809705d40d3825107b206ac025808b019e01dc94080cd031e325c6ab88b301fa0ff417183b30ad6046c49c8c6881fb49141c0815b0b1a1e7c24b85530885033603b8c850dbd01de06681ab0116012c0fb8159070201dc03d80cf07b2069c0ba80fd0a1e154c0eb40fd82ba07a408a8626819b012c03680770356022c0fb838107b2069c0c780fd0199033e045804b03560f640d381dd031e325c6ab831d03e2033c0fb8077070203342a88c5d03ad033e0f8889d248a17a406741f1a50e01ec44e41dd8096077403d807703df13d46b741dd824e22cc04583d9025a0d8a066d26902cd032622884928117012c0f881ef03da23f40d583d904a2069c0ba89370706022c0ee80cd0ad215ac1d98297132213f408b84ff0dae0322066c1a70356022c02581ed03e207bc47e80cd0da21534025808b03da069c0d588fd03de07c406692b90da2516c0fd8545237e055a0fdc08b009607b436881ab0a82160c0fd872c819b0e0c49b822502b615342a180cd009e2dd491c8248819b1144066422582ea03242a38551011a006c19285730492128467a886283bb022c02581ed03560e0c49b81f103de0f6412881a7073e0eac1a081dd0f16321416741dd87b2069c0c788b305ce1b3c45f80c8819b02341928862819303240ae408b809607b41ec81a702ea1bcc20286dd289e0d04955836b0cca230c88c85810449012e0ee81ab070624dc066901103ba06ac1c180cd0116012c1ec81a702ea1cb436e824102ce46449554241a89e056ca568cbd224508960ba8926833728244358a1e822b464436e40cd811607740d583d904a2069c49b8383019a325c2c081150b020e0c2a8835e819b154c0ee81ab070624dc04583d904a205d42c0819b019a333400d8c25098a21520cdc251022b2b7442a40fd8b02236a045c08b01fa154c04940fd8116154c47e808b009607740d583d904a24b1c046917105460a7c0378115192e03f41c1819a840f3d547af84651ed1066e2c08c9717de0054234892e822b012c0ee81ab0a1e24dc1c1866321820c9411240fd884e36a4635408b809607740d380fd11fa022c08a928d00d6043c2a7808c822b022c07e88fd09ea1bf2045c25101fa23f40ba808b05420e9408a88750545045647e825105420e94642817509b613541ef8572811707740d58251022a0e0c0454115880a5142045c1ab03ba069c04540fd83ba012c0d582511b021cb42c1408f8cf603c2045c93703d1012e02581a703ba0f6407e808b04a21bc40ba81ab0a9a07ec946811507663284103808f047a21f4087890100d602342c1819b239e182a103d28d021e15342c18705083507ee07e84c326c9022e48080930116154452340fd83560e0c49b83d91182069c0ae815b0da203261a286d102b603247a782d118b503261688894809707740d5838310ae05d402580c901fa154c0fd81d681fb109412340c9809607740d58383126e0f6446081a7050607a428f81870192080c1209365104a17940b486cf28b646fc387815726d61cec02980fd040e381473e8ffb1da200a404b80850eaa0ec2103c47b0fa6))))) (q (q (q (ReplayFast.packedGroup 6 0xc3e26d81a90356234475c80490232472c0348d1b009206ac18b85cf030d04665b58bff101e028c08c929681430fdc0d483cd0196028431d9475101d0c1617d85830942122c24284cb2586137431285bd21a234cc2f180270dea45a412b85732a763204345864701462b6217dc1a90356035466d9473267a0f3455282230142259c3e685bd066236a477886450146229485894b9066a4a1a17bd03f04f50bd61e688ec85d700642c142e781b647a20edceb903b644aa160c727055d0a6e42091e905364b0215acd5f1f650abe0b4820f0e3d0ab6192820f0bd24eaa03cc079030d09be511826f0c950aa60b5838d28990a8e234909085230e8462a40b585820a4405a80b115090a4616080b5167509e62a68a50817b13d40f880bc84ef2c9c4d240f981f23a440808e5281f303e40838ee284ab46ec3864243948a33c2110d063210e11ac725421184c6083639581ac840f13dc340851883d3368406685ae839b36840668a22837319ec81e41a38942306c96040cd80de4bb4066926e812f025c041414fa4f244aa0a4c5811c6903ae7b7846f1ef9035e06b82068107160404140d781d6035c7a9413185ce3d9208dc09300de3694420824281d711bc2318f6281af088410340bd8a9a11d205cc3cd04a209dc05e91050c4a0fdc68580e6812f16041a3846308de416a041c7c105d641da028cce702b60b8c9d240198a9a00642a9809301720c1402881a90b02035c0418096819f033c0f4408382e6020ca8d80eb1445020e11881cd0102020c06740eb9082546c2ea84a122562fdc45287ce81af154c05c83050b02189475c83c7091a41da067c48d107100662a9809301720c140b980512a761a6c3508c3f11f61894281854d0b020aac3788841004e4bac40080d7054617c4067811b0032084463f83c6803324c400c81ce80a3154c30885810172154c049854d02e60aa4420805110c60abc16e80eb07460e941ff81ad1f1a140c400820d12623f8a075c2dd10824e9497740518aa6006c2a9809301720aa40b9838501d60ffc0d3854d1082068c1ab819d0baa05242a9926f09c212a40a7813119c20c3c02882790c15068e1c283ff02ee154c93885f1035e068a075c1b90aa6024c05c82a902e615340d68175025e095407585f10b4a4a440d78ce081d709542a980b9035a1534049817310820aa400d91b719ee05d41c280eb055a0ff41ab8ce709f24a5ca8740eb87aa04bc67b817505ba05cc6ab80c105221a9c07587cf0ade135c25382a705ee322419b83b30892182a148cce105f601d440791ca84ab154c04980b9055206b41ea812f19ee05d40dc83850a9a05cc0ae92ed0baa17b426a8255019e2bec08d81e9027a0ad212acc3906721d6494888dd04aa24f20dcc3850aa6024c05c82a902e616042a6815f080225b45f481b90cb20bd42e481ad02ea33dc09783d510f215740ea8ec08107020c09e89b0842f0ddc7f1411b8102073c0418018817316042a9809302360c1404080b90092123410b40b98aa6024c05c811b010206ac1488c0900360c5e280857324b24c1a148c553012651dc08d42179c56041c6de411b8aa6184408d8553012607362468e44823702e40d4854d0a1a54ec118850f0356154c041899b13ae26c42bc857d027a317c4e5897f02b627348b086b9116a1dec4ec91091902051c148846b08da3da205cc55301720e1c49c809310d902e605c850f0a02143408d83851a8a0d0c1e9831707524a5a08dc0b9060a143c280850d05ba073418d80bd023618940139296839b0e6c1ce929681b303641af83ab08d6391206cd077209e11b471a40b9860a15340ae850f0a1a154c0499133039a0e1c1c288790ffe0c041ea80d501b202e46e08217148902e60ae80d901aa024c08180b9042f085c7228e3510820eae234835e817302e46e040d9810602044eb810301b223c44cd41cd8aa6024c0e643058aa618420e6c1cd06090d1e3e0902108d240f2182c93910d90bae232904e852334ec98942898f060112132cc310109025e148826508d6419c04b82888523025c8238809051316041824265812e38b41448808841327144e181251331025e04b82eb0b02392404b82eb08e2160483f40978006025c132820909423ae414890892276246435b4291a5323ae2104c097041209966c48d2b0b8223ca104c2910412409c3fe85812081082604b8003041244ec00183070ae614048444209a266025c26b84d504ca21041838209211214342878fbb1dda426c7f4909d1e460d1c165c80b0515099626b80970a9a42248998f31009209ec165826507310a4604b80031c3239045fd85c1052244cc2218df10016012441a8dbf09ea20046e48e2d01f609ec130839885232fec00192970a0238e204bc09711410a262c08e48812f19ec04b80830756153442082892266143c28685011e36058c33d8445000635947ed8fb320f61f44400828b0bda3b943c090790f7a0a42144c00305110eae33d90668513359494c40978cf6409a02fc06f00860a22019c09304062dd4037808d24f20104019823722560f1c7558eff1e12396c7d9809701f20a1c02f85f31d4900ce77e8f191d5a3c3472f80fb00650e061c083ab20ae11a483643ab870216041d58469210d0eae2c090628703423c2c090a686d7179c2508ec92486132a1b1d05706c638f461a903708c6) (ReplayFast.packedGroup 6 0x8fc019928500de01a401d801500c500ee942806900de413c8178fb31fbe3b9caa6825d04c207ac74c4015802a40847e88edb0bc20c8479d813d033500562318fb11fae005477085bb00760c8425681e51e6e1e3a019c00b0126010411f806100be24bc4a9803300c6059478a84631e1d018e7ff84631ff100ce049823f0bf2006c0378da524f200d48958d9d0d6200cc0818165193d0106005809300c2006c04b806f011a4a1493c804105fa02946b8892f25aa08cc03140a58cf60184005809705fa006c6cb92d50ce6428a030c0fd00164a3c021809316ea0234963806d00c208fc07580a50a1e160a075c00b00862dd42e58163088502960528fb11e2a3f5c770906101d6416a052c0a508d23b9c78f8fdf210a3ecc075c2cb188902968528eef1fd63f04792828b0bc24c52030c82d01d6002c021808d00da4b1c5ba80fd251e017c03085830a1a06bc4978141027a02947578f151e02111c79d40a582ca3ffc80b80a51f9903ae005804316ea03ac798850f002a0a8c83741638506002a075c0eb001503f6005913301d7010c5ba82828017160c00580eb1c6a0f1c71a846f1c3a302407e40eb8bf203aa07ec01b253103ae239867b01d640ba005c58300be002c72280fd0bd2179c2f28e011c4e088429283270032080c0cd40fd80160c94722400b8b06002c83b81630a1e2aca005c0fd0016058e14b80c6801711ac2c1805f0a1e002c098c29703f9002e798800b105a058c41a8f1481fb11c42c181b901d7143c15c405f9ede017c0758f5d195a32bc94c8f7881d703f40758429052e04c207ec219095a03ac2148cad195e08a46f3802f1ef212147b280fd1f06178c75c84a1252e16f496182a704ae1a0c7c38f850bba16dc62c921b085d03f602d8219095a042407e422981d612442c1421b80d2086a075c24d01d5087608284b30205017e2c1824d00be379c33d847108d63df47ae8f65105a0c1a02fc24d043a017c7ae80eb25a23e1c037809324f247ac11b8e671ea20d4c7a3810709660c8c507421d9eca04c42348c351ef9086612683c683b335ac0ca418d8b8e05dc2b98685292d060e02193d681cb1bcc96892d50e3d00361ff8d2501c900160498097047e08dc0c1820f0432001445293ab267e527c1338290800b060c04b816904320d8c64083250b2e083c0ec8093000a08dc11e823f007200340c688d7151a09045a8418d91aa08c4470818d13ce0f44148890e8433025c0fec20f258107660498097000a08dc11f803921ee0d4a0c1c0390126025c002823f03b2056c0c18f611eae118c7b3418383fa057201bc15d0036025c2878501003216040d680d902ea00e40218183006e0864827403781b2023403692c70406111c10c8f6f1e3e3b9c7ef907f02ca401411c86ed006e3eca10cc283078d07f609e8141156e0b4461741eb831235b20edc4f90a2d06de3409218812f025c0ac414fa58e010c0a741af82ba54ec118419b899a488a052c2cb2445023e04780a4823f21841c240ab8406047a03dc2030156066c9218203003201ec10180ab033653cc03792dc833702ac101912b0d3e06bc0cd858108e906be1018eb90156179c76440ab84064b040d78eb921a202aa0d7c19b0b0247a410188132582080c0c385c10bc62334306419b84060baa0b9c071035902ae8f4912b16da05ca03dc203035e01ec01a80ab0b06080c0d785f50432066c37b84370035066e10e8203035e07f40f585f526da2f940cd8d130359066e10181af0452114447081fd03b617d40f5836b00f6086496e82b5087210dc10e923725564db45f29297035e4a1c0fe83fd0bea01ec0d688c7003a13fc0db8a4d057e1b8c0cd813d0ce62fd2114c203110e06ba10ec203035e01ec10c92dd06d6076c01a80ab172a160a055c203035e01ec10c92dd06d607f4250847f0156499c14d4219840606bc03d836b2256086493e84748433080c00c40ab843a02ac114870283d7080c0d781eb2486080c0f587c51d7107ae10181db035e01ec10c92dd24fa44aa0edc1af009e076a0d7d1e903d64b0208cc23f070d028e2a98922814302841688b7a81432e2c09e819101422e3c39485830aa60abc24684ed01023da401c8e2a81432e2c9b881a91569026629c815a80e3026c0d581a900e20354a3994af01a247fc99e83cd04460944024896714463bc405088a5013211d42c087cd27aa06bc2e280a3067a302c65781630b11028e5b58251079a046405141af96d60fdc37b880302330cd4a5c8d4e813301c40d594af03524cf406a8223013603440248967023202844528b6b04a247fc17d85bd11e610542c080990682059a08cd2c305de05ca050cda9112101c60d481ab00e204640d7806919fa472c33180a0835f046426d8071099205cc2f180210b020c141924021892a008208cc071099212840d481ab25821f3c03a83f716d6046467e805704da0c3c2de88f3035e160c395829508261054764861d244e22148918166861f01c426492c1035606a425087cf16d6046467e826d00ae11d42c081af132a06a40d5860325d2302a0d7c581049a06ba136cbf70bce1bc4a9d842108e904661fb807504da44b40504071894206a40d58eb911a2012408c87cf035206ac4688eb9009204648e5807100d2136c5ff830f062e16040c38d1b0b9d0c5e75c85830a1e302465681631905)) (q (ReplayFast.packedGroup 6 0x2f446c58553002a006c481819d252e35540cb4061803e013c0288a1f00c201fc48389ba80ff0964030c01f009e006c4c24051803e013c0f9801f08021bcc03f8d4900a212341888d7502564a5c03080d900de01d423a843f0b4103669768bdd1cdd01868f481871226025c03480fc80a3014406c808700c1036600f804f06b628746a4817f0ee2030c4d2407f803e013c0288bd10802154c18884a106b61bcc282929925d6391c265809710820734122824706f61cea028c01f009e01ec4e7404f809e1ca41558c81035629640e7807b035201444d889d7133604f402f877100724a9c00c8611030d01460278a590e520fd41be85830aa61ca42c18c810d560142027c0d902ca073c02786b30af606a40d593711332160c39589c3287e26dc3b8807f038e210c3898651258103662a9804f02ca073c35983f500320df4028c1a90b02002c028803901b205a4110416582ca154400d85810016055429a82c282cb160c03d872b009e10540b2817b120e07dc43f8d0482f706ac39581a9138626644d887710726051600d81450a4505960d581a902ca0dc425289b682cb13d425d80bd891a07c4803404f82ca013c47c8a32809f06ac4d78165057212341fa943f003628242a6827909ea0f2c16e826106f202f414d81f102f63eb44ec909106da24fc0278c5282cb073c0d481ab138a26bc0458a33287e1dc450481c707960b741bc8c010ef20b9c0ca408baa7621343478a090242059200fc08b003e06a41248a1506d2034441682b9091a10542c081f7200d0ae6131872b035628cc3b889ae84931ca40d4824904c60862124c1a919021ca48ae85eb091a0abc25085830cb209240e78d3b02b630bc64e825684933204394853b0015007e12481cf14161ae41b4801f13760fac6c294c312c21dec08e84f10e7a09043cc401f94160da40458a1f080e09240e7814105722874393801f038a017c4ff8383103a1d4c4d242b98116287c29481a71d7244ac30a89a48493022c50f81f38de62612045c1f317a207cc15c801b19f207cc15c801b14161c4404589bb02ee092494b42b9849a07cc50582c5137609640e78bed108a1cf415c42c58e22241c04581ce85731604684868f086a4fac28a81cf049313c435e41f38e2206a406881f305720b14960858104910b1638881a901a2114422d801b09ea0b0e01a929683e747c4161845108b614fc00d81f2858747c496091e9296a4dac2d384fd0082006c878841e857f1284378872b12ba0ae42c1936b0132137a15cc26300150ad65058955091a352a154cc130095034616180008093012492d80d0854b050c89542a38b020dba041c08302b10a6e1018640852b24d42c142918aa60a92072c48701c907762a681dc817f153405f428b86c60e020fdc65103f50a1e15581ac84ef1c9c66142758a9a2f82136c0b914510566249815881931544064426b82ee2a52133c55312f909862a68d2e84a7154c428424b8e4e1dfa120c553280908ce46a8a6684532354544404182f20102111c54d09d107fe3d78222838b1c9c9ed41bd8aa6310a0d0d29906dd031e0638f3101b106366b08277020505961b8891b027a0e24154411386aa025a074c6431a0d01965aa82bd020500ee378810311021ffc3529415176e003c0b280e90aa618fc31c8113117600ec0d0819f07fe27045c9815d0da207fc5f3403b917605dca0a86f1007605dca0a86a500ca09aca6a8253049604a401288110026168a089c1770aa60b541cf83a705ba0b845c982a706d243240ae8c2908ae42f45dd91e526ca209417f86ef037a027c75040e982ca063400780e9176e040c06a8d6102250636081870b07b62c52074c727037610740744165831a05945db418d958a0fcc0d68f9310fa003c9b8882f02b905961e781ac822716bc3888553022605743598ea31872226436641138de213d40c68c28820f160471441018ca61954349858b05b219fa074c10301d20b145aa40ed8a2a1ddc27c943681c7314426f4055a10e002c1999171044219ec8f990a6805f056c022400182b60004470800b11c20932000c6d10002050409e8ac102b600bc3959099008b154c005402f8356050409e8a39185e2afca1f8aad005e04740b293990d1e51bc63e8abb153201ec4a78a8e805f2afca1f8aad0e9603b498286250d1e1dbc3b29369151e0dfc52a81c48003056c3688f6d0202044c0838de5000200bc21a8071225500be6558ca9005d000603d84ad1eda32ac6548eb323d20004017c4711eee4a647ad400180aa13bc3f587ef25361d340428045000200bc79e80e31eb60a1c0278f44820f1b440ad81131eda08a48f48da5020d08a608984a100e244ac0219165258d044e0ad86d11eda044c083c67b1ef504067b68107020208a2089c6d102b63db40ad86d100be1cac33986791f0236a408941ff83fe1f8a114ceb300e2399210cc15b039e30bc02f41eba84e35a20f3cb05135d07961c283ff069106e627a8ae48293052471441af884628220cdc551281103c6021809681571bfc05580f10a59058e6d5808c81fb012469340eb8112021c01240df89ea1534040848d04f207c471b40a5a556298a033c55309d210ec23b8adf0d7d018e2a980de80c3115446640418dea13fc94b403b889209d2019c5e100ce079a00ac24d00170184005805f0126080c020823d046e) (q (ReplayFast.packedGroup 6 0x21c11c80bd1a9a366427c91bc817b000c1ba81030aee32941598a0880d301f40018033039e0dd4204810309ba138c254951300d2004c08e88eb0dbe05bc6a68cc70ec501762f680948067001c27a80330b3211642a186cb0d8a43c450a80bd00ba149c4dc40bd806613d400184590a86179436285990d9643c42048a230e5a19a2019c40917a200cc27a80070006102408180bd142618bc03b824d08ee008c228872d0e3a138c0338527129902f60198409017602f205fd47d119502ee05d824c817b13d424681f1212202ee07a872c806713d4001803300eb0f1c24681f120c900ce0198b4f081206b42048085006601d437884f502ea0f742b980bb11921c3a05dc4f50c364f3c925831c810b1bc427a8bd1035a15cc1ee85590c36239203ac72722c500ce27a8007000600cc4dc805d142a1c9c13b8287247614c202ec003000e0dd4204810300ba0b4c4d1841913f900ce20481a7002201fa015c4f50a9a2a84207400780ae00cc204800702ba13d418f804f00ea00ac2a6807700ff1bc427a81770ae615342548477004601fc10386ef009a126203bc48d03e201dc848407f88ee1144878852680eb1024003815d0066015c18f837500ea4a8203bc003091a003c0f8908880eb013c27a854d08320e0c02580bd0046209c4e0404f87b613d42a6872704ee09d42cc87bb0605004639380108067000c0278103034e053402781770812001c0ae84f500560f840018103135a15dc39a8bf3140e1edc03a80330fc228cc111826b0852127425c806707d1013e20482c7073206b40018409000e05740ba80bf020605341ec82cd0402275c67f804a8057000c081862f009e15dc03b89ad034e270c45a802a80ef000c081804f0aee155431983990c4a0c7c1ed8c4d0e1e1c9c3479415010a01fc0d389af03ce01dc4d04085916a305442e407f938a26dc35a80778dc24e3a027c6250056013ca0a80758e221024003880702b9013e001802b116a040c31783e100ea281c4e188b9009d01d6001802b020618cc1cc862507b61c3c347831f08120e0c45a800702ba01d40258077133207844db40778d421a6c2a6817711760ba4a18811103b607740b3407580060f840818075034e01dc45c915480ef0aec4f64075916a09fa015c003020618cc1cc862507c200ac03a8c4d0e4e282445c89af00960aec4fd40758006040c31983990c5e0f8450388b9135a012c100402b8c4a50540154033800601d4081402b8056000c0818633073218bc3128409000e0574519803300eb047409789ad19362fca019c6c5217a088c31185a88057000c081862f0c4a1024003815d07c20dd4a0a8a33236e00ac4d68bf30b661edc053876d0612047485e86a70006040c31983990c4a369c667402b8812001c0ae8003020613d42a68633073205d4607812f00ce538a003c2bb0006050435c83e106ea040c16682c700ea00cc1c583b7077616543d287a90f461f843fc87671042051c0b584bf0f321b94015805b0cf602143a4910f0e9e1d746458123097a001c05d40338d72000c1f08375020600cc2af85610ac6159424f852b0fe61fec3f888330f5620845f5833b0b2a1ec437285fb05b617f44678698806701d435c83e106ea00cc338825e80eb0b3400181410d720f841ba81030c5a18a433b86e510421e8c3f88595065e051c0da82db0bc23454624403382821ae40198bda80c3101c1464033859a050435c83e106ea01842ca87a90f461fe4410814700661e62030c1b10006050435c837502060e4416d82d700c2051c3f987f11066185c4108beb0f621b942fd85fd0d31018635c8375006e0184019848c80c3205433e40378006040c01983e8804f080450981cb13ad007ea5e91d302b1000e00184a1006e007c68d8eb925922f2c294807f00ed007e01b8003003e10240308075004e036c937827117a204aa03ac58d279e10fc2de84f508ea36840ac4027800600dc013926f04e2313c095402780c2000c01b802700ea01fe1d1831110ed01d60018d4922561104407852900c200dc25086f31a5244ec09591e52292073c489807501b22f740b08037003e0aec13f8d2d13dd009e31280271a5204ac03b827119f603bc5ee92c080ef1284694812b051e22aa030c003003e10245e8889f00af0b1c1cc4003806e160c00f84090e5a0154001863d00ad000e37884a11d72000c89d8883229221f417940039ab6000c33586751afa083c6ba4057806e007c20485830e5a1bc402b8bd1252d015e00f8409006e160c39686430e0a1c1c02a86f1094215b427b83bf00ae11048f290cf034a3b1a02bd12b00ae147202ac583094205fc03b8d1b086a03a40de87050932147402b83be808349bc331865d0942137c22a80c5006a010408a863b10dd01462c08054809f069c4d640378aa6007c204801b009e153401b805117a24a62028c2970a9a0334151403783fa00da027c04f080e154c18886f302ee14a404b858101ca0682027c55302ee007c204801b12064a5c94c8197225631fc0d280cb1631007e03f858101fa007c027805100fe1cb40308165886a0a52030c01f009e014450f8061039e26ec98680db01fa007c027805100fe1cb4250926f09be346c31b829081fb007c0278051143e01840e78d8b00fe007c02780510e5a05dc4418903163101fe028801f009e01840e78a1f0b06) (ReplayFast.packedGroup 6 0x26940d38d8a802b001c01481cf005a27fc00181030aee005409a8c5e805b05f4008857b000e00a4359800302061ffc50e862f079225cc42c94c1106e029c0c689f10e7a093460982170f3100a600181a903560044388803704124dc40e78907002206a43888003035600dc1049371039e00b401483c7091a015c09a800b0b02075c83240578022000c45a8a13020615dca0b81e318be1de44fc8a070eda20cc2ce8204806f000c081802d0aee1cac01b8981001604d462f884d136d00de0168981002215fc1f9872b0006040c0058135282e078c3bc877b0efa1db43b28847183a1c5c09b81ff160205b469089c8805b00a400889ad13321caca9d83d1116a4dc434789a3039e0fd40168821120e123488b86e6805b00442bf83f3217220fca0b8717026a1aac207800a8053000c008871102061be4092857504120fcc9b8857f039e00a44d087bf106220fc14e83608053004400187110df208249b881cf024a22d44d181030aea18bc1e5837905ba1f6c3b688330df60814347831503aa241c45e40118006040c0088029005a1cac519862f035610544d78859287e029c6a88a0901721d1c4fd82b713b100b60148011005a28cc0d489c5035626bc04580f6805b00a4001801102061be4317802d142a00dc4d78973106242e40d48859287e271406880a71aa21294178854d09ea02e406d89c100ed00de0d58010805b09340148003020615d4008848d033206ba014c0110e5200a4142802d00673484175402d8006004464080290d92073c0d582ab0e52040c09b81c10c96035401682f91d4e20c45d290b9035252dc10a402d8006035432581c1016a3a9a014c0110e5206a40e8854d043100460038a1f0052001c440841d13e2139400881cf000e22044ff87270006040c01689a50aee31ec15889bb03762782016c007110227fc0e28969137610045788a0a80231c9c00881a70cbe0212014c007143a000c0818029134a25cc41d87410c5e06b4a1f885903660ebc6d189ff014e04743c980aa8053000c014800702062874325862f1632057c332858120ce19cc849402987b200a40ae802d02ea1bcc6bf854d025e019c263402d800e000c014815d034e26ec0818a1d0aea1ba44ff804b09ca0f0c3df89f1106200b41058a0a805b05d419f4029800e069c4dd8003020628742ba802913fe012c3df89f118c220c2014c00702ea069c0018103143a15d431786f319ee04bc01487790ef620cc3d38c930df60e241c5868f0b2a282c1098269060100a600389bb1b0a52dc14c89f0804f0a6402540078052000c013854d039e154c24680bd0032001c16382bb073200b450a81cb13f500b616383990576009c00c8553000e00b419285e50bc6308c73789ee805b009c2a9848d000616041e390768053000c013854d039e154c24680bd078e006400382c705760e641ed80290e4e0b0483b4029800628544fd825103da0ff4a3e82a115ba083c04b4027858e009c014822520ca009c112867720cd00a60018399154a009c0198029091a19c433d802d049a41a44b78d5d257a0252016c24d20d241b436c92ad20d500a60018399154a009c1ba8409200e35dc0148385070e0a640554029800600cc0e780272122003c05e8375200e0aec166839900ba001c05f802d04e608b411c8e9b1fc238dc014805904c900b6001800f1f6e0ee4818843b20ca19cc845861924ba0a9c491870709ee28544fd91370a3209448ff891e804f01740138ec900d208d411f823b04060c942fc80070b0602fc02b80c50576016c01b82c7005900de7f2803720d5016e71480371bf500b602d82bb019a3e3c2dc802d011d033691180370f1e3ecc9fd8988818b41547d58e211faa16e401682c700b2023e144917280af000c2fc802700ba3b240348583017e08d411d85bd064a48e428a877709ee23ec02b808f0189015e44b8056818b047400183750812040c396864b1422196c1ca83b503161c9435586e504be208c1f1876d0612267a05fc00700060dd434787050dce3c9c411837b1066360a034c0270b7a01747648625000600cc0e785f9017a0c94003837502064044681900100d23ff491c84891fea3824257821d1d02023c34787050eae463c793864b1426142c47b408f8a2a1ddc27b88fb23fe3cfa034c00306ea080c2de8007088a52cc9618fc70c8a248c50a82bb03da27ea013c02706ea402433c9000804f000c1ba8033039e017403485f9017a001c2048103004e35ec15d8057011e1cb405f8beb061620dc39e86e50d564aac05589ef06f627b205fc08f0e5a2f440628a1313f21c7405f40c5811e1fb44fc40278066073c2fc8027017b0dd416740278006040c31983990c5e001c20482cd0576009c047d41507b6248c1c389fb047631aa034c24d0649017602e85e90bc6179c2f2858d000600cc0e783750812160c0348a23001e1c1430283c509ba12a4a89953f198a189c1c2838703ca25040d640698b06178c04786bb0bc6165c2c6800302060fa4335860500d2402a047c5830bc6165c2c680030206402483383e90c0a01a608f834480bb000c08180690bfe089402e91d480d3000c51185af0b3200cc0e781030bfe160c49184530e0a25940c3815900d24aec57b80bd018a09540478e6b06f610b44a240c5839e069c4a08c2f02b634347bb40bd80fa00cc0e78409070e)))) (q (q (ReplayFast.packedGroup 6 0x2e9c536858514d1017e0d6805f174e300c0868d211cd609b440f80a8810700c40c880db0422241c0d680830976009c3f48099002a29a2058c0bd091a206c83240778c62192c8334013a4d204bc09686df002652c403580b0801b1c9c4a8800c80df1c9c13a9497049500c6018817d032201bc0d6807702fa032c39485830a9a1ca4157915d055606440e182f3018a04f48e980d703d2033a065c07702fa064406580e7091a02f40a282f301022fdc1928e931ada38aa073c01b09421cac2c1800b018a0afc90881550069031630180c4819702f403b80a7225610a424680cb010211f2065c0a7225601743ea87d71876226c5a0872b2a7614342c1407782fa03541e38a5300ee02e4113805900ba22d4592801516364b8412186110126142205cc3c701433a442c08e9880ef1ca41e3848d055e41da037c0310196294c03784a122ca01bc6a980a700ee02bc42c8027168101de037817d03221ca48ae80830b06196411886210c8e04f45ec860300bd01be3ef806f00b205f406a864b015e297401e8e9480df02bc3ef8bcd00ee2cf2018c03101ea01bc52980af0fbe0282057c9070c1d028605c80f5014202bca1f8b691712016c1f7824d082a1fdc3bc892503262d9411840b9815e50fc0be828521e603a4488824c815f03d4050817d032202bc14280990c1e2f32057cb6701161f7c5e640a181ea023c05080b90462020c48380ae817309343949371015f00545b740a1811e15dc07a817d03220fdc04c8231027a317c05080b901ce0de41bf807103a5026605683f704a20f34228809903360a7c35683410765026612883cd12ce01c4961827d0c89020e2a881d080df00c452983cd01ea05f403791330106279c17b408381020f1c0a4406f81020f1c07a8149079a0f1c0be81910126279c07b808300de058c046800f14e2348404c9199015d03de1c782f481070f1c04140998322026400540f58196294c39580f704f203d207bc72b01020f1c71a40f5832200e400540cb82fa01ee0c88553041a160a018ca5301ea01ec3b8889b0fae05f40c88081017a1234018847d088a10a48f48173225501ee07b807b0e521ebc1e6817d03222c5c07c88e1027a010404080bd091a00545b78251055a520471591711ed10106250817f1a0e05cc065804118fd03e625d80da81ef4dc4470890701b503d60be81910b0606b441682eb1a4200ba077c1c9062503161268583105a03ba04dc0230189011e14b820f09c5009689592c124de068c0a188410136086c0128047048903be89580ef0a1a54ea077d2c92256140407784cf17ee4b049d9926e81df164c59f4085976a2cac53b8d91010903a65c4808f14d903960728b75054903968f480ef029d038e255857281c31bc40ba84a11f264bac2c140df8de61bc439640dda96a270203cc06b00f1000e28d800281b7037c00140a18142000a06cc0f9000503462b88002819b1b54001407380e6000a062c701000502fe2978002817b13b400140818102000a05bd4fb000502d658a8002816751dc00140b18502000a057c8d3000502b655580028157507400140a993aa000a04aca8b0005023ea3780028117350c001408590a6000a03bcc7d000501d6054800280d302bc001405d8162000a02dc0dd00050166059800280a703ec001403d89d6000a01bc0ff000500b608480028053041400140278592000a011c2d10005005615e80028023000c1648a9a801b056c517805e801305d40134007807a0952001c023039e00542c080110006040c00383c70bfe05a4a9b4007801200340088023039e15ec00a858100521bac003800302062f4401681a7134a05c42bb8037108621143b688330eca0ebc62b897313fe28743788573093a1cdc29086a52a2604740b5835912aa31e410b40378012111401181cf00520044003921f13e203cca2284e28013008c0e780290022001c016800910861fcc90f89f117ca04d434640098006040c0148007005a069c4d2857702e206445e8800d0022008c0e7857b002a160443486eb0eda1f844198c5712e627fc50e86f10ae61274254873709e6505435286250a2a544c214843d025213043e48025016e02b402984550012038476f402d8052008c0e78011000e362a006c00d088a00dc2788023039e00a40088007005a004401181cf0af600a4003817d035a2f944f88057a43e1acc9e84037801a15b42b58011004600a438880070006040c08b8c5119ce4e140d389a50aee00dc3b6883318ae0ebc4b989ff143a505414c8d54806f008c08b8c510022073c79f8651108618d2006c5690046003408b80e2801b00542c084f9001a25942b480290022001c94484dd01b61f2432893471375003627b803709e2123c01181cf002a160401480110e22001c00181030e5a362c0d386bd14160ffc79c9203295e12c438280ed0a3a003411f9366806f008c0e780150b0200a40088007004213e421e87f51b15008e27a8003002a160403a8023006e00a40088007120e114420f89bb0a4e1aac0a98a0b0ca204ea011c02917a2000c00a85810046151c2a283c7001e23fc0b484d523a900de423877d108a1cf43d3884310661db400a85810052004438880070006040c09a94171376069c0a9819d134a0ebc505897307da28744aa82b50d6a0cb44e082d51175005641680290022001c0e78015005b) (q (ReplayFast.packedGroup 6 0x7c01180031476036c24682ed155e0dc40128acb158e0fc4553804b002100960028023003e000c51d82ed155e0dc424680db07ba25441608383145e056c7a6401f803e1cb4126808101b602f400580391c69007e0028003004628ec013801f004a009e0028023000628ec562803d005a02040138a9b181e02c40a492c7008d00b600286f30006008c51d81750aa6004460783d900ba0054553804b0dba09442028fa9055204bc48481c90ea2290466c4029800a008c008400f9206026a001c0230005001e2a9824d086a09041b2851c8007001c001807d001e00c4016802906e20f04090816f0ec61db401b8180805b003c003803102fa00b42a98054806f029c00d824c805b0d740d64029800e003c0188005155e154c0b2400782fa001c06a805b005200f40504029800e008c05a40078062000c007817d005221c40308023005a122401b803d000e028201bc003001e123c2a9804102ba00c40be803b176e2de408c80ed0d660dc4981900e805b003c2a98029000605f40168b75000e028433d8e9a805b00c400780030aa605f412e8499005a05640268037037e0ee4101922f04f501360be80310082057400780030aa600a443880610b060f6c0ac80370e1e50540fd868f009a00f45db824f16f101360508fb320d248bc11c8932806f154c24c8453112d00b6818902302b219d42298897206500a6002806900ea0164001807d00820574018817d0046256c068806129e215ec359802916f20dc40908319056605bc09f81390aae1d843b18739107e18d41e0822b0d2e0402014c04102ba1acc01880610046003c2a98003005a00fc09480290da210b45f38b92805305dc014402d80621a940bb8023001e154c001804102ba14643bb84f109f2010c35e8b9300530ffc16e92031259000e0118003001e018c0078553008205740be802d006e53c443881770006003c01886f1014e061c23a8445009a00a402981851b8e19bc26d8e3a809b02aca9b89830d9a1a1c4004037801e154c001803702fa003c00185cd012900de0508e9b1b7619bc0c3803709b63a7a016c0310146003a001c00f0062028c00140218da222548368581210d000e011800f008200c4378817d005a05245e8803d009a154c0ae8021035a000c71e8d3f0d6606748f48bb6800717044c186cd0b3e1a1c12b84a90092000a026c04102ba00b40a4803d001e00c424285e7247201345db86b31c7a1264366402d801e01040ae80310de205f40168445090a06b45e8804d012a03cc0ce880109e2019401e8bb716aa15ec02b40659e2e47fc05b4037815600dc0148e52809b003c02a8030805b003c0be8553119a008421e8255005a02da007c0bd010205240588041010204c4049817d13ce02c411e804d001e02e413d805a809b02c405e80b9009a016a020c041016201044388297041e149a02ec00500e60332020c5510a2205f40d68551033a02540be81ad029606740cf805d008202b401886f1011203ac032809f227501960a8952d163101760be80730359016e0be805900ba31cc0c64041806205f40128259042100c601180310f2e016a018c00500822b240188da3002a2d6202dc00500822b24032803080830014018808f00822b1402d8065817a020405880db041e05a40268cfb0e59016e0028041011e1e5c56280311b460192026c3250bd205a4308800b1c6a00e464c806b250608f41ff834f24f20e5a018c17d004600c4047808500831dc401240318046009c5974025826202c200dc4350aa6134a00cc019003605dc481929702624a640cb84f9012e009426d85d50eb62c3a009cb4f00fd001601880050026007e12688891a3605fc21a801f0e0a06243bb40138026008c9b8813d0a3e0644126855303560104097812724d2016c7b3804d1cc600f40148b7906e2076202dd26902b647646238ce718a201e4055802109be4a2401e85c10a26129c1b98bb6808309340d580df0aa604f428f819100ce0f646ab818f018201040ad8009021601ec5db8b5b007a016c771407b849a06ac06f80090182154c0ba872700f600f4771805b16b218bc833918f07be025203dc00900c901060d5813d00823d9c01e845d0cca0192033c1ab00ce01047b38727007a192c5da8d911ee5019e0d58c0318c62c441b3872d16324aac33288a3043d01360d5858124d23d9c0298e62808306ac2c08bb7007a3d9a009c1750322235413189070356010400987270aa2024423b80bb00ce253438e914a802706ac131872d00f60134009837108322df2026c26303560134396407b84c606ac396837500bf004c026c05f1202355c0268cbe80bf098c0d5872d01be15445c68091083212a4025893f01b9004e0d5826301be2e3404884770952004c069404191aa06ac13180df2949007e68d825302fe154c0618455003e4b02002c0bd032202040588297041e4b04020851f00be041c61a85810009017e0058c030072031a020c03101b62352018c0310322020c02080b10c22083c0d1805f02ba08c447081c3045230fc005808b267e056ca3f823280bf02c419285e902d2083c9b88023002a01ec8af805f044e035405c407b814a29ea02fd15f114a29a2020c19100f602bc118813d00be02641268191035a1ca4020405f80be026601387e880bf06b402f8729082a1604543803d1aba40047b38371002a) (ReplayFast.packedGroup 5 0xc00280070b0606ac2068729082a104c008800f026603b400e82e3086a10ec92a8351069a077406c8b4705250046000802b185216440ee400f85ba34dc4ac400d800600140048007284e154c0dc81eb001a003c01f88ac801f00242a98005000606ac3bb8435087a48bc9b180d8801b003c006895900da4d9a007c55303a20002006c97f05d61ca40004005801e00242a881b9000a004c004800f0aa2003434080070006005435381ab002e007409482df04ce470c077864b0021005e27a8087011207e40758017054e1bdc071401788ae1b2c0ab81ee802b000c004800f0e56098a009c00f00060054395800f00121544001800d00261ee4064401584c60022007c00d0012000c00780150fbe343a00ac0091302000a009c97b23bd003e00280090aa6000c00681b707ea1a04003884d07960b743538379001e25646b481eb188e00740bc84f903b6099c0d580ef068609bc0248011842a2a7c74e400f8b5a1ca420b400d8006001c640800d0002003c44580090aa60fd42c184150e560d44172942d0d5208948a1400f8012154c0018007190200041fa8d6903d6311c00e84f905c6076c1be81ab0482470c21d8483069e160c0fa81ed045e104c39586f705ee005c12d400d88ee0026003800304f20024000872919020abc69d811306aa010c14194d88013001c13c80390126000c1be811b00120d4c0b480b08013024c036823701e20232000c001000a2f8c19540078352000e00381a70006001c004800d281a026a006c00d0012003c00380030e4e154c00980110c62192c06a8b191d3a03cc0298ee880271c9c2a980770023368c04d400f849a0036003800901b60204007800d0291003e20383110306346404b92ed06aa33ea006c40706220f1c07280190a5211d2004c009001a02041e3800f02ba15345288e28801f000c007802314f61acc28f8009001a0f1c04081490162279c049829702d2083c05c828b031a0144a3e809a801f069c003400d800e069c3cb8003000e0024006802302ba1bc42a9817714ee29ec01e86b320da00841ff800f07b6005453180f305320944a4c400f81aa0634748400d8026001a004c0090aa6093402a872c8013001c0d380070006003a003c0050006008c51d801f0012003456580e1000e036c24682ed155e0dc456383f109462a9a003c0070312006a006c01f0e4e09340124009800a008c008801f0de2000c51d81750012106427a8aaf0ae60dc402f804f00dd00260028003004628ec00f83dd001a00140118ac5007a007c0018a3b001225040104009800a05740118acb003e1bc40018a3b155e216c55b8029001200545534011800a))) (q (ReplayFast.packedGroup 3 0x40d58005001215342c080b30c06236a004c003001206a4000800502ce000c0d580bf2a3203543018035217a13d4111834b24b500260018001035600141e5837917420b741a184230b0202fca8c830d1296507c04e4001800600042c08005000f025403880be8003000c0d4824d0002001c41681df0015001e0d58002800320b41268003000e143c0d4800902d20abc19480008013000c0d48097038e00ba003c0811c7e001600280090006154c00387770a32544c85e8483091e160c20a8af712de1372003c009001a021c0028007001e311c087912118521b0c21d8483002e2092007c0090aa60034043808903f2) (q (ReplayFast.packedGroup 2 0x2400280be801700240018005082a02ca004c0030352001c00081ab000a0024521800b02ce10542c1400b800606a40d58009000e290c2c080448013002400280630161002600280090016160404a400b849a04c2004c0710005001e0048005000600cc2c080068013000c004837d082a0baa004c0030352) (ReplayFast.packedGroup 0 0x1000a00242c080030016236a001c0090006001c2a68ba68013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36506 : (runProg 6 (evenMask 217) (s36506,get4 s36506 0) p36506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h44 h56 h60 h64 h72 h76 h80 h103 h104 h106 h112 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u106 Z2356 106) 109) 112)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R (R Z7705 u44 44) u104 104),(R u1 Z4 1)⟩,⟨Z988,(R Z4828 u72 72),Z988,Z988⟩,⟨(R u93 Z1592 93),Z6018,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6817 u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u12 Z159 12),(R Z4044 u72 72),(R Z7813 u104 104),(R u12 Z159 12)⟩,⟨(R Z1147 u88 88),Z5155,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1847,Z6228,Z1847,Z1847⟩,⟨(R u113 Z2921 113),(R Z6985 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4322,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1337,Z5367,Z1337,Z1337⟩,⟨(R u106 Z2164 106),(R Z6504 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3182 u64 64),(R Z7226 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4598,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1460 u76 76),Z5611,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u112 (R u80 Z2480 80) 112),(R Z6646 u44 44),(R u112 (R u80 Z2480 80) 112),(R u112 (R u80 Z2480 80) 112)⟩,⟨Z3488,Z7393,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7740 u64 64),(R u65 Z30 65)⟩,⟨Z1004,(R Z4859 u72 72),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6062,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),(R Z6849 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4149,(R Z7836 u64 64),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),Z5216,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6274,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u106 Z2989 106),(R Z7019 u44 44),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z471 12),Z4383,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1368,Z5441,Z1368,Z1368⟩,⟨Z2204,(R Z6542 u44 44),Z2204,Z2204⟩,⟨(R Z3260 u111 111),(R (R Z7277 u44 44) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4755 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1490 93),Z5674,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z6680,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3569,(R Z7521 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R Z7762 u64 64),(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),Z5067,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u106 Z1756 106),Z6114,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2779,Z6869,Z2779,Z2779⟩⟩,⟨⟨Z281,Z4203,Z281,Z281⟩,⟨(R u24 Z1213 24),Z5257,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1949,Z6378,Z1949,Z1949⟩,⟨Z3038,Z7089,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z522 12),Z4470,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1400,Z5508,Z1400,Z1400⟩,⟨Z2235,(R Z6576 u44 44),Z2235,Z2235⟩,⟨Z3337,Z7323,Z3337,Z3337⟩⟩,⟨⟨Z905,(R Z4778 u72 72),Z905,Z905⟩,⟨(R u29 Z1506 29),Z5759,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),(R Z6730 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,(R Z7556 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3998 u72 72),(R Z7795 u64 64),(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),Z5101,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨Z2831,Z6912,Z2831,Z2831⟩⟩,⟨⟨(R Z322 u39 39),Z4258,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),Z5316,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z6422 u44 44),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7144 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z564,Z4546,Z564,Z564⟩,⟨(R u12 Z1419 12),Z5549,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2306 45),(R Z6608 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,(R Z7363 u44 44),Z3432,Z3432⟩⟩,⟨⟨Z936,(R Z4802 u72 72),Z936,Z936⟩,⟨(R u29 Z1554 29),Z5986,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2591 49),(R Z6772 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,(R Z7612 u44 44),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7713 u44 44),(R u1 Z18 1)⟩,⟨Z992,(R Z4837 u72 72),Z992,Z992⟩,⟨Z1606,(R Z6026 u64 64),Z1606,Z1606⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6832 u44 44),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z183,Z4123,(R Z7818 u44 44),Z183⟩,⟨(R u24 Z1155 24),Z5182,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1854,Z6242,Z1854,Z1854⟩,⟨(R u113 Z2934 113),Z6996,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4334,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1345,Z5380,Z1345,Z1345⟩,⟨(R u106 Z2171 106),Z6512,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3205 u110 110),(R Z7249 u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u80 Z708 80),Z4619,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1468 29),Z5624,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2498 49),Z6656,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3495,Z7490,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R Z7744 u104 104),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),(R Z4870 u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1712,(R Z6072 u104 104),Z1712,Z1712⟩,⟨(R u56 Z2737 56),(R (R Z6856 u44 44) u104 104),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z249,Z4167,Z7844,Z249⟩,⟨Z1200,Z5225,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6286,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2994 u124 124),Z7039,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4388,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1381,Z5454,Z1381,Z1381⟩,⟨(R Z2211 u44 44),Z6550,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u112 Z3300 112),(R Z7291 u64 64),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R Z4759 u72 72),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u93 Z1494 93),Z5707,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z6694,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,(R Z7530 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R Z7772 u104 104),(R u65 Z68 65)⟩,⟨(R Z1041 u88 88),Z5077,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1787 u39 39),Z6134,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2783 u120 120),(R Z6877 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z291,Z4215,Z291,Z291⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5266,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1969,Z6384,Z1969,Z1969⟩,⟨Z3044,Z7093,Z3044,Z3044⟩⟩,⟨⟨Z550,Z4491,Z550,Z550⟩,⟨Z1404,Z5519,Z1404,Z1404⟩,⟨(R Z2240 u111 111),Z6584,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3352,(R Z7345 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z920,(R Z4785 u72 72),Z920,Z920⟩,⟨(R u29 Z1510 29),Z5788,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2555 113),Z6743,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,Z7582,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4005 u72 72),(R (R Z7799 u44 44) u104 104),(R u65 Z115 65)⟩,⟨Z1127,Z5114,Z1127,Z1127⟩,⟨Z1824,Z6196,Z1824,Z1824⟩,⟨(R u56 Z2841 56),Z6946,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u103 Z341 103),Z4276,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1304,Z5330,Z1304,Z1304⟩,⟨Z2043,Z6430,Z2043,Z2043⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7153 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z579 12),Z4553,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5558,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2322 109),(R Z6616 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3439,(R Z7371 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z960,(R Z4811 u72 72),Z960,Z960⟩,⟨(R u29 Z1564 29),Z5994,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2605 113),Z6793,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3679,Z7618,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R (R Z7717 u44 44) u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z996 24),(R Z4843 u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1645,Z6036,Z1645,Z1645⟩,⟨(R (R Z2679 u120 120) u124 124),Z6839,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z191 u76 76),Z4132,(R (R Z7822 u44 44) u64 64),(R Z191 u76 76)⟩,⟨Z1167,Z5197,Z1167,Z1167⟩,⟨Z1864,Z6256,Z1864,Z1864⟩,⟨(R u60 Z2947 60),(R (R Z7009 u44 44) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z5389,Z1353,Z1353⟩,⟨(R u106 Z2178 106),Z6520,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3211,(R Z7257 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4691,Z724,Z724⟩,⟨(R u29 Z1477 29),Z5653,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z6664,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,Z7495,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R Z7748 u44 44),(R u1 Z40 1)⟩,⟨Z1019,(R Z4893 u72 72),Z1019,Z1019⟩,⟨(R Z1736 u42 42),Z6082,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2749 56),(R Z6860 u104 104),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z261,Z4188,Z261,Z261⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5237,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1936,Z6350,Z1936,Z1936⟩,⟨(R u60 Z3003 60),Z7054,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u106 Z505 106),Z4418,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1385,Z5464,Z1385,Z1385⟩,⟨Z2215,Z6560,Z2215,Z2215⟩,⟨Z3318,Z7310,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4768 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),Z5716,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),(R Z6708 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3596,(R Z7538 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,(R Z3983 u72 72),(R Z7776 u44 44),Z87⟩,⟨(R u93 Z1070 93),Z5087,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),Z6146,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2787,(R Z6893 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u72 72),Z4231,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5275,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z1975 u110 110),Z6406,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3048 u124 124),Z7119,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z556,Z4510,Z556,Z556⟩,⟨Z1409,Z5531,Z1409,Z1409⟩,⟨(R u112 Z2273 112),Z6592,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3375,(R Z7352 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z924,(R Z4789 u72 72),Z924,Z924⟩,⟨(R u93 Z1530 93),Z5954,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2575,(R Z6756 u104 104),Z2575,Z2575⟩,⟨Z3649,(R Z7596 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4012 u72 72),(R Z7803 u104 104),(R u65 Z125 65)⟩,⟨Z1139,Z5132,Z1139,Z1139⟩,⟨Z1831,(R Z6204 u104 104),Z1831,Z1831⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6952 u44 44),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4292,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1322,Z5343,Z1322,Z1322⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7165,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4567,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5587,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2326 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R Z7377 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z969,(R Z4815 u72 72),Z969,Z969⟩,⟨(R u29 Z1568 29),(R Z6002 u44 44),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2615 113),Z6801,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3716,Z7688,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7733 u104 104),(R u65 Z26 65)⟩,⟨(R u24 Z1000 24),(R Z4850 u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6050,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4138,(R (R Z7832 u44 44) u64 64),(R u1 Z200 1)⟩,⟨Z1192,Z5210,Z1192,Z1192⟩,⟨(R Z1869 u104 104),(R Z6264 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2971 u42 42),(R (R Z7015 u64 64) u104 104),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4374,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨(R (R u106 Z2185 106) u110 110),Z6534,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3235 u64 64),(R Z7266 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4751 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z5663,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R Z6672 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,Z7513,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R (R Z7753 u44 44) u64 64),(R u1 Z44 1)⟩,⟨Z1029,Z5061,Z1029,Z1029⟩,⟨Z1751,Z6092,Z1751,Z1751⟩,⟨Z2769,(R Z6864 u44 44),Z2769,Z2769⟩⟩,⟨⟨Z267,Z4195,Z267,Z267⟩,⟨(R u24 Z1209 24),Z5248,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1945,Z6366,Z1945,Z1945⟩,⟨(R u60 Z3009 60),Z7084,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z516 12),Z4446,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1393,Z5475,Z1393,Z1393⟩,⟨Z2224,(R Z6568 u64 64),Z2224,Z2224⟩,⟨Z3327,Z7316,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4772 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5741,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R Z6723 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3616,(R Z7547 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3992 u72 72),(R (R Z7781 u44 44) u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z5091,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),Z6156,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2827 103),Z6906,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z299 u72 72),Z4250,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1261 29),Z5301,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2019 103),Z6414,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z3054 60),Z7135,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4516,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1413,Z5540,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R Z6600 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3385,Z7356,Z3385,Z3385⟩⟩,⟨⟨Z931,(R Z4798 u72 72),Z931,Z931⟩,⟨(R u93 Z1534 93),Z5974,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2587 49),Z6768,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3654,(R (R Z7605 u44 44) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4026 u72 72),(R Z7808 u104 104),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),Z5142,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1840 u44 44),Z6214,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6958 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u24 Z356 24),Z4314,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1329,Z5361,Z1329,Z1329⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6496,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3158,(R Z7187 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4584,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,Z5599,Z1440,Z1440⟩,⟨(R u45 Z2339 45),(R Z6634 u44 44),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3462,(R (R Z7382 u44 44) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z980,(R Z4824 u72 72),Z980,Z980⟩,⟨(R u93 Z1582 93),Z6010,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2628,(R Z6810 u104 104),Z2628,Z2628⟩,⟨Z3722,(R Z7696 u64 64),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,(R Z7706 u104 104),(R u1 Z8 1)⟩,⟨Z989,(R Z4829 u72 72),Z989,Z989⟩,⟨(R u93 Z1593 93),Z6020,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u60 Z2648 60),Z6829,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4046 u72 72),(R (R Z7814 u64 64) u104 104),(R u12 Z161 12)⟩,⟨Z1148,Z5156,Z1148,Z1148⟩,⟨Z1848,(R Z6230 u64 64),Z1848,Z1848⟩,⟨(R u113 Z2927 113),Z6987,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4323,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1341,Z5371,Z1341,Z1341⟩,⟨(R u106 Z2165 106),(R Z6506 u44 44),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3183,(R Z7240 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z693 u16 16),Z4599,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5615,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112),(R Z6648 u44 44),(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112)⟩,⟨Z3489,(R Z7394 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R (R Z7741 u44 44) u104 104),(R u65 Z31 65)⟩,⟨Z1005,(R Z4862 u72 72),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6066,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2731,Z6850,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z4151,(R Z7839 u64 64),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),Z5220,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1905 109),Z6278,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2990,(R Z7020 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R Z484 u42 42),Z4384,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1369,Z5444,Z1369,Z1369⟩,⟨Z2206,(R Z6544 u44 44),Z2206,Z2206⟩,⟨(R Z3261 u111 111),Z7278,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4756 u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1491 93),Z5679,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),Z6682,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,Z7522,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R (R Z7769 u44 44) u104 104),(R u65 Z65 65)⟩,⟨(R Z1037 u88 88),Z5072,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1761,Z6118,Z1761,Z1761⟩,⟨Z2780,Z6872,Z2780,Z2780⟩⟩,⟨⟨Z282,Z4206,Z282,Z282⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5258,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1950,Z6379,Z1950,Z1950⟩,⟨Z3041,Z7090,Z3041,Z3041⟩⟩,⟨⟨Z524,Z4471,Z524,Z524⟩,⟨Z1401,Z5510,Z1401,Z1401⟩,⟨(R Z2236 u111 111),Z6578,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3339,(R Z7325 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z906,(R Z4782 u72 72),Z906,Z906⟩,⟨(R u29 Z1507 29),Z5760,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),Z6737,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,Z7559,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3999 u72 72),(R Z7796 u64 64),(R u1 Z102 1)⟩,⟨(R u24 Z1108 24),Z5104,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1819,Z6190,Z1819,Z1819⟩,⟨(R u103 Z2832 103),(R Z6925 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4262,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),Z5318,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z6424 u44 44),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7145 u44 44) u104 104),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4547,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 Z1420 60),Z5550,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2309 45),(R Z6610 u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3433,Z7364,Z3433,Z3433⟩⟩,⟨⟨Z941,(R Z4803 u72 72),Z941,Z941⟩,⟨(R u29 Z1555 29),Z5988,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2602 113),Z6773,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3674,(R Z7614 u44 44),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R Z7714 u44 44),(R u65 Z19 65)⟩,⟨Z993,(R Z4838 u72 72),Z993,Z993⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6028 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6833,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4124,(R Z7819 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1156 24),Z5193,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1858,Z6244,Z1858,Z1858⟩,⟨(R u113 Z2939 113),(R Z7001 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z406,Z4336,Z406,Z406⟩,⟨Z1346,Z5381,Z1346,Z1346⟩,⟨(R u106 Z2172 106),Z6514,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3207 u110 110),(R Z7250 u44 44),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u80 Z709 80),Z4620,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1469 29),Z5641,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),Z6658,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,Z7491,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R Z7745 u104 104),(R u1 Z37 1)⟩,⟨Z1009,(R Z4874 u72 72),Z1009,Z1009⟩,⟨Z1725,(R Z6074 u44 44),Z1725,Z1725⟩,⟨Z2743,(R Z6857 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z255,Z4183,(R Z7845 u64 64),Z255⟩,⟨(R u24 Z1202 24),Z5229,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z1917 109),Z6288,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2999,(R Z7045 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z502,Z4399,Z502,Z502⟩,⟨Z1382,Z5455,Z1382,Z1382⟩,⟨(R Z2212 u44 44),Z6552,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u112 Z3306 112),(R Z7292 u64 64),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z4762 u72 72),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u93 Z1495 93),Z5708,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z6696,Z2522,Z2522⟩,⟨Z3579,(R Z7532 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3978 u72 72),(R Z7773 u104 104),(R u65 Z69 65)⟩,⟨Z1042,Z5078,Z1042,Z1042⟩,⟨(R Z1788 u39 39),(R Z6138 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2784 u120 120),(R Z6883 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z292,Z4216,Z292,Z292⟩,⟨(R u24 Z1218 24),Z5267,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6386,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3045,(R Z7100 u44 44),Z3045,Z3045⟩⟩,⟨⟨Z551,Z4492,Z551,Z551⟩,⟨Z1406,Z5522,Z1406,Z1406⟩,⟨(R Z2241 u111 111),Z6586,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3357,(R Z7346 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z921,(R Z4786 u72 72),Z921,Z921⟩,⟨(R u93 Z1527 93),Z5806,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R Z6747 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3642,Z7586,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u72 72),(R (R Z7800 u44 44) u104 104),(R u65 Z116 65)⟩,⟨Z1128,Z5117,Z1128,Z1128⟩,⟨Z1825,Z6198,Z1825,Z1825⟩,⟨(R u56 Z2843 56),Z6949,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u103 Z342 103),Z4277,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,Z5340,Z1307,Z1307⟩,⟨(R u56 Z2046 56),Z6432,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7154 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4555,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1425 12),Z5575,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2323 109),(R Z6618 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R Z7372 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z962,(R Z4812 u72 72),Z962,Z962⟩,⟨(R u29 Z1565 29),Z5996,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2612 113),Z6795,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3689,(R Z7622 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7722 u64 64),(R u65 Z23 65)⟩,⟨Z997,(R Z4847 u72 72),Z997,Z997⟩,⟨(R u80 Z1648 80),Z6038,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6840 u104 104),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4134,(R Z7823 u44 44),(R (R Z192 u72 72) u76 76)⟩,⟨Z1186,Z5198,Z1186,Z1186⟩,⟨(R Z1865 u104 104),Z6258,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 Z2950 60),(R Z7010 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z5406,Z1354,Z1354⟩,⟨(R u106 Z2182 106),Z6524,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3232 u64 64),(R Z7258 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4730,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),Z5654,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z6666,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7496,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7749 u44 44),(R u1 Z41 1)⟩,⟨Z1023,(R Z4903 u72 72),Z1023,Z1023⟩,⟨(R Z1737 u42 42),Z6084,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u56 Z2750 56),(R Z6861 u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z262,Z4190,Z262,Z262⟩,⟨(R u24 Z1206 24),Z5241,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1937,Z6352,Z1937,Z1937⟩,⟨(R u60 Z3005 60),Z7066,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4422,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,Z5467,Z1388,Z1388⟩,⟨Z2217,Z6562,Z2217,Z2217⟩,⟨Z3319,Z7311,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4769 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),Z5719,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),(R Z6712 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R (R Z7539 u44 44) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R Z3988 u72 72),(R Z7777 u44 44),Z88⟩,⟨(R u93 Z1076 93),Z5088,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),Z6148,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u56 Z2789 56),(R Z6894 u44 44),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4246,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u24 Z1222 24),Z5276,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6408,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3049 u124 124),(R Z7120 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z557,Z4511,Z557,Z557⟩,⟨Z1410,Z5532,Z1410,Z1410⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6594,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3378,Z7353,Z3378,Z3378⟩⟩,⟨⟨Z926,(R Z4790 u72 72),Z926,Z926⟩,⟨(R u93 Z1531 93),Z5958,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2576 49),(R Z6757 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3651,(R Z7597 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4013 u72 72),(R Z7804 u104 104),(R u65 Z126 65)⟩,⟨Z1140,Z5137,Z1140,Z1140⟩,⟨Z1834,(R Z6208 u44 44),Z1834,Z1834⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6953,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4306,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1323,Z5352,Z1323,Z1323⟩,⟨(R u45 Z2096 45),Z6444,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7169 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4568,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u12 Z1430 12),Z5588,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R Z6628 u64 64) u104 104),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3456,(R Z7378 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z970,(R Z4816 u72 72),Z970,Z970⟩,⟨(R u29 Z1569 29),(R Z6004 u44 44),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2616 113),(R Z6805 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3718,(R Z7689 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R Z7734 u44 44),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),(R Z4853 u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6052,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),Z6845,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4142,Z7833,(R u65 Z221 65)⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨(R Z1870 u104 104),(R Z6268 u44 44),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u106 Z2978 106),(R Z7016 u44 44),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z455,Z4378,Z455,Z455⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨(R (R u106 Z2187 106) u110 110),Z6536,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3237,(R Z7267 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z750,(R Z4752 u72 72),Z750,Z750⟩,⟨(R u93 Z1487 93),Z5666,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z6674,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,(R Z7515 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,Z7757,(R u1 Z45 1)⟩,⟨Z1030,Z5062,Z1030,Z1030⟩,⟨(R u106 Z1752 106),Z6096,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2770,(R Z6865 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z268,Z4198,Z268,Z268⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5249,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1946,Z6368,Z1946,Z1946⟩,⟨Z3012,Z7085,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z518 12),Z4462,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1394,Z5479,Z1394,Z1394⟩,⟨Z2225,(R Z6570 u104 104),Z2225,Z2225⟩,⟨Z3328,Z7317,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4773 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5742,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R Z6724 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3618,Z7552,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3994 u72 72),(R Z7786 u64 64),(R u1 Z92 1)⟩,⟨Z1091,Z5092,Z1091,Z1091⟩,⟨(R u103 Z1809 103),(R Z6168 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2828,(R Z6909 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z300,Z4251,Z300,Z300⟩,⟨(R u29 Z1267 29),Z5302,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2022 103),Z6416,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3056 60),(R Z7136 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4517,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1414,Z5541,Z1414,Z1414⟩,⟨(R u45 Z2300 45),(R (R Z6602 u44 44) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3388,Z7360,Z3388,Z3388⟩⟩,⟨⟨Z932,(R Z4799 u72 72),Z932,Z932⟩,⟨(R u93 Z1535 93),Z5976,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2588 49),Z6769,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3656,(R Z7607 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4027 u72 72),(R Z7809 u104 104),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z5147,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1843 u44 44),Z6216,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6960,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z357,Z4316,Z357,Z357⟩,⟨Z1330,Z5362,Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z6498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3179 u64 64),Z7206,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4586,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,Z5606,Z1441,Z1441⟩,⟨(R u45 Z2394 45),(R Z6636 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3463,Z7386,Z3463,Z3463⟩⟩,⟨⟨Z981,(R Z4825 u72 72),Z981,Z981⟩,⟨(R u93 Z1583 93),Z6012,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6811 u44 44),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,⟨Z3724,(R Z7697 u104 104),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R (R Z7711 u64 64) u104 104),(R u1 Z9 1)⟩,⟨(R u24 Z990 24),(R Z4832 u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 Z1594 93),Z6022,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2664,Z6830,Z2664,Z2664⟩⟩,⟨⟨Z164,(R Z4047 u72 72),(R (R Z7816 u64 64) u104 104),Z164⟩,⟨(R u24 Z1151 24),Z5163,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1852,(R Z6232 u64 64),Z1852,Z1852⟩,⟨(R u113 Z2928 113),(R Z6991 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z366,Z4326,Z366,Z366⟩,⟨Z1342,Z5373,Z1342,Z1342⟩,⟨(R u106 Z2166 106),(R Z6508 u44 44),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3195,(R Z7241 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R Z694 u16 16),Z4614,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5616,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u49 Z2490 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,(R Z7396 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7742 u104 104),(R u65 Z34 65)⟩,⟨(R u24 Z1006 24),(R Z4866 u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6068,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,Z6853,Z2734,Z2734⟩⟩,⟨⟨Z244,Z4152,(R Z7841 u64 64),Z244⟩,⟨(R Z1198 u88 88),Z5223,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1906 109),Z6280,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u106 Z2991 106),Z7029,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z491,Z4386,Z491,Z491⟩,⟨Z1370,Z5445,Z1370,Z1370⟩,⟨Z2209,Z6546,Z2209,Z2209⟩,⟨(R Z3263 u111 111),(R Z7282 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4757 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1492 93),Z5696,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),Z6684,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3574,(R Z7524 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7770 u104 104),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z5073,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1765,Z6126,Z1765,Z1765⟩,⟨(R Z2781 u120 120),(R Z6873 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z283,Z4210,Z283,Z283⟩,⟨(R u24 Z1215 24),Z5259,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1956,Z6380,Z1956,Z1956⟩,⟨Z3042,Z7091,Z3042,Z3042⟩⟩,⟨⟨Z528,Z4476,Z528,Z528⟩,⟨Z1402,Z5511,Z1402,Z1402⟩,⟨(R Z2237 u111 111),Z6580,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3341,Z7330,Z3341,Z3341⟩⟩,⟨⟨Z907,(R Z4783 u72 72),Z907,Z907⟩,⟨(R u29 Z1508 29),Z5777,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),(R Z6740 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,(R Z7565 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4002 u72 72),(R (R Z7797 u44 44) u104 104),(R u1 Z103 1)⟩,⟨(R u24 Z1111 24),Z5105,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1821,Z6192,Z1821,Z1821⟩,⟨(R u103 Z2833 103),Z6930,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z325 u39 39),Z4266,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1293 93),Z5328,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6426,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7147 u104 104),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4550,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1421 12),Z5553,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2310 45),(R Z6612 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3434,(R Z7369 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z957,(R Z4804 u72 72),Z957,Z957⟩,⟨(R u29 Z1556 29),Z5990,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2603 113),Z6777,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3675,(R Z7615 u44 44),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R Z7715 u44 44),(R u65 Z20 65)⟩,⟨(R u24 Z994 24),(R Z4839 u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u80 Z1642 80),Z6030,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2677 u120 120),Z6837,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4126,(R Z7820 u44 44),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1158 24),Z5194,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1859,Z6252,Z1859,Z1859⟩,⟨Z2942,(R Z7002 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),Z4346,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5384,Z1347,Z1347⟩,⟨(R u106 Z2176 106),Z6516,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3208 u110 110),Z7251,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u80 Z711 80),Z4686,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1473 29),Z5642,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z6660,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z7492,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7746 u104 104),(R u1 Z38 1)⟩,⟨Z1017,(R Z4875 u72 72),Z1017,Z1017⟩,⟨(R Z1734 u42 42),Z6078,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2746 56),(R Z6858 u104 104),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z256,Z4186,Z7846,Z256⟩,⟨(R u24 Z1203 24),Z5235,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1924,(R Z6290 u64 64),Z1924,Z1924⟩,⟨(R u60 Z3000 60),Z7047,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u106 Z503 106),Z4414,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1383,Z5458,Z1383,Z1383⟩,⟨(R Z2213 u44 44),Z6554,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7307,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4766 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),Z5711,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),(R Z6700 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3979 u72 72),(R Z7774 u104 104),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z5079,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z6140 u104 104),Z1789,Z1789⟩,⟨Z2785,Z6887,Z2785,Z2785⟩⟩,⟨⟨Z293,Z4219,Z293,Z293⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5268,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6394,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3046 u124 124),(R Z7106 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z554,Z4506,Z554,Z554⟩,⟨Z1407,Z5523,Z1407,Z1407⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6588,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3359,Z7347,Z3359,Z3359⟩⟩,⟨⟨Z922,(R Z4787 u72 72),Z922,Z922⟩,⟨(R u93 Z1528 93),Z5816,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),Z6750,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,(R Z7587 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4007 u72 72),(R (R Z7801 u44 44) u104 104),(R u65 Z117 65)⟩,⟨Z1131,Z5126,Z1131,Z1131⟩,⟨Z1828,Z6200,Z1828,Z1828⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6950,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z343,Z4280,Z343,Z343⟩,⟨Z1317,Z5341,Z1317,Z1317⟩,⟨(R u56 Z2049 56),Z6434,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7158,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4556,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u60 Z1426 60),Z5576,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),(R Z6620 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z7375 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z967,(R Z4813 u72 72),Z967,Z967⟩,⟨(R u29 Z1566 29),(R Z5998 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2613 113),(R Z6799 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3691,Z7625,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,Z7725,(R u65 Z24 65)⟩,⟨Z998,(R Z4848 u72 72),Z998,Z998⟩,⟨(R u80 Z1651 80),Z6046,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2682 49),(R Z6841 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4135,(R Z7825 u44 44),(R (R Z193 u72 72) u76 76)⟩,⟨Z1187,Z5199,Z1187,Z1187⟩,⟨(R Z1866 u104 104),Z6260,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u60 Z2959 60),(R Z7011 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5407,Z1355,Z1355⟩,⟨(R (R u106 Z2183 106) u110 110),Z6528,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3233 u64 64),(R Z7264 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4731,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),Z5657,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6668,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7499,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7751 u44 44),(R u1 Z42 1)⟩,⟨Z1024,Z5057,Z1024,Z1024⟩,⟨(R u106 Z1749 106),Z6086,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2754,(R (R Z6862 u64 64) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z263,Z4192,Z263,Z263⟩,⟨(R u24 Z1207 24),Z5245,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1940,Z6358,Z1940,Z1940⟩,⟨(R u60 Z3006 60),(R Z7067 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z512,Z4426,Z512,Z512⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨Z2219,Z6564,Z2219,Z2219⟩,⟨Z3320,(R Z7313 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4770 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z5723,Z1500,Z1500⟩,⟨(R u49 Z2529 49),Z6713,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R (R Z7545 u64 64) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3990 u72 72),(R Z7779 u44 44),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z5089,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),Z6150,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 Z2792 56),(R Z6900 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4247,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1254,Z5279,Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z6410,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z3050 u124 124),(R Z7121 u44 44),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z558,Z4512,Z558,Z558⟩,⟨Z1411,Z5533,Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z6596,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R Z7354 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z927,(R Z4793 u72 72),Z927,Z927⟩,⟨(R u93 Z1532 93),Z5962,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),(R Z6763 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3652,(R Z7598 u44 44),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4015 u72 72),(R Z7806 u104 104),(R u65 Z127 65)⟩,⟨Z1141,Z5138,Z1141,Z1141⟩,⟨Z1837,Z6210,Z1837,Z1837⟩,⟨(R u56 Z2852 56),Z6954,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z347 u72 72),Z4310,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,Z5353,Z1327,Z1327⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6448 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7180 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4582,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5592,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2337 45),(R Z6630 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,(R Z7379 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z971,(R Z4817 u72 72),Z971,Z971⟩,⟨(R u93 Z1580 93),Z6006,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2617 113),Z6807,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3719,(R Z7690 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,Z7735,(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),(R Z4857 u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6058,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),(R Z6847 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4146,Z7834,(R u65 Z226 65)⟩,⟨Z1194,Z5212,Z1194,Z1194⟩,⟨Z1871,Z6270,Z1871,Z1871⟩,⟨Z2979,(R Z7017 u44 44),Z2979,Z2979⟩⟩,⟨⟨Z459,Z4379,Z459,Z459⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6538 u104 104),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3242,(R Z7269 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z755 80),(R Z4753 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1488 93),Z5670,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6676,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,Z7516,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R Z7758 u64 64),(R u65 Z62 65)⟩,⟨Z1031,Z5063,Z1031,Z1031⟩,⟨(R u106 Z1753 106),(R Z6100 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2777,(R Z6867 u44 44),Z2777,Z2777⟩⟩,⟨⟨Z269,Z4199,Z269,Z269⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5252,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1947,(R Z6374 u44 44),Z1947,Z1947⟩,⟨Z3018,Z7086,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z519 12),Z4466,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1395,Z5480,Z1395,Z1395⟩,⟨Z2229,(R Z6572 u104 104),Z2229,Z2229⟩,⟨Z3333,Z7318,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4774 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),Z5752,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),Z6725,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,Z7553,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3995 u72 72),Z7789,(R u1 Z99 1)⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨(R u103 Z1810 103),Z6172,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u103 Z2829 103),(R Z6910 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z308,Z4254,Z308,Z308⟩,⟨(R u93 Z1281 93),Z5312,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z6418 u104 104),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u60 Z3061 60),(R Z7137 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4519,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1416 12),Z5542,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2302 45),(R (R Z6604 u44 44) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3413,(R Z7361 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z933,(R Z4800 u72 72),Z933,Z933⟩,⟨(R u93 Z1536 93),Z5978,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2589 49),Z6770,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3660,(R Z7608 u104 104),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z141,(R Z4042 u72 72),(R Z7810 u104 104),Z141⟩,⟨(R Z1145 u88 88),Z5148,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1844 u44 44),Z6218,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6983,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u24 Z359 24),Z4318,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1335,Z5363,Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z6500,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3180 u64 64),Z7209,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,Z4587,Z671,Z671⟩,⟨Z1444,Z5607,Z1444,Z1444⟩,⟨(R u45 Z2395 45),(R Z6638 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,(R Z7387 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z985,(R Z4826 u72 72),Z985,Z985⟩,⟨(R u93 Z1590 93),Z6014,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6812,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,⟨Z3733,(R Z7698 u44 44),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7712 u44 44),(R u1 Z12 1)⟩,⟨Z991,(R Z4836 u72 72),Z991,Z991⟩,⟨(R u93 Z1595 93),Z6024,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2670,(R Z6831 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z177,Z4122,(R (R Z7817 u64 64) u104 104),Z177⟩,⟨(R u24 Z1154 24),Z5164,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1853,Z6238,Z1853,Z1853⟩,⟨(R u113 Z2933 113),(R Z6994 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4327,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1343,Z5376,Z1343,Z1343⟩,⟨(R u106 Z2170 106),Z6510,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3199,(R Z7247 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z695 u16 16),Z4615,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5623,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u49 Z2497 49),Z6654,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3493,(R Z7397 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7743 u104 104),Z35⟩,⟨(R u24 Z1007 24),(R Z4867 u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6070 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2736 56),(R Z6855 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z247,Z4155,(R Z7842 u64 64),Z247⟩,⟨(R Z1199 u88 88),Z5224,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6284,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u106 Z2992 106),(R Z7030 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4387,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1380,Z5448,Z1380,Z1380⟩,⟨(R Z2210 u44 44),Z6548,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u112 Z3293 112),Z7285,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R Z4758 u72 72),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u93 Z1493 93),Z5697,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),(R Z6688 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,Z7525,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R Z7771 u104 104),(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),Z5076,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1773,Z6130,Z1773,Z1773⟩,⟨(R Z2782 u120 120),Z6876,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z290,Z4211,Z290,Z290⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5262,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨Z3043,Z7092,Z3043,Z3043⟩⟩,⟨⟨Z531,Z4490,Z531,Z531⟩,⟨Z1403,Z5512,Z1403,Z1403⟩,⟨(R Z2238 u111 111),Z6582,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3351,(R Z7331 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z908,(R Z4784 u72 72),Z908,Z908⟩,⟨(R u29 Z1509 29),Z5778,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R Z6741 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R Z7581 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4003 u72 72),(R (R Z7798 u44 44) u104 104),(R u1 Z104 1)⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨Z1822,Z6194,Z1822,Z1822⟩,⟨(R Z2835 u120 120),(R Z6931 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z340,Z4274,Z340,Z340⟩,⟨(R u93 Z1299 93),Z5329,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2042 56),Z6428,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7151 u64 64) u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4551,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 Z1422 60),Z5557,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2312 45),(R Z6614 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3437,(R (R Z7370 u44 44) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z959,(R Z4807 u72 72),Z959,Z959⟩,⟨(R u29 Z1557 29),Z5992,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2604 113),(R Z6778 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3677,(R Z7616 u44 44),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R Z7716 u44 44),(R u65 Z21 65)⟩,⟨(R u24 Z995 24),(R Z4840 u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1644 80),Z6034,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2678 u124 124),(R Z6838 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z190 u72 72),Z4130,(R Z7821 u44 44),(R Z190 u72 72)⟩,⟨Z1160,Z5196,Z1160,Z1160⟩,⟨Z1860,Z6254,Z1860,Z1860⟩,⟨Z2946,(R Z7008 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5388,Z1348,Z1348⟩,⟨(R u106 Z2177 106),Z6518,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3209 u110 110),(R Z7256 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z722 u110 110),Z4687,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1476 29),Z5652,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2507 113),Z6662,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,(R Z7494 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R (R Z7747 u64 64) u104 104),(R u1 Z39 1)⟩,⟨Z1018,(R Z4892 u72 72),Z1018,Z1018⟩,⟨Z1735,Z6080,Z1735,Z1735⟩,⟨(R u56 Z2748 56),(R Z6859 u104 104),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z258,Z4187,(R Z7848 u64 64),Z258⟩,⟨(R u24 Z1204 24),Z5236,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1935,(R Z6292 u64 64),Z1935,Z1935⟩,⟨(R u60 Z3002 60),(R Z7052 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u106 Z504 106),Z4415,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨(R Z2214 u44 44),Z6556,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3317,Z7309,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4767 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),Z5715,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),Z6704,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,Z7534,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3982 u72 72),(R (R Z7775 u64 64) u104 104),(R u65 Z71 65)⟩,⟨Z1065,Z5082,Z1065,Z1065⟩,⟨(R Z1791 u39 39),(R Z6142 u44 44),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2786 u120 120),Z6890,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z4220,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5271,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6400 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z3047 u124 124),Z7118,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z555,Z4508,Z555,Z555⟩,⟨Z1408,Z5526,Z1408,Z1408⟩,⟨(R u106 Z2270 106),Z6590,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3373,Z7351,Z3373,Z3373⟩⟩,⟨⟨Z923,(R Z4788 u72 72),Z923,Z923⟩,⟨(R u93 Z1529 93),Z5862,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2558 113),Z6751,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3645,(R Z7589 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4011 u72 72),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u65 Z118 65)⟩,⟨Z1138,Z5128,Z1138,Z1138⟩,⟨Z1830,(R Z6202 u104 104),Z1830,Z1830⟩,⟨(R u56 Z2846 56),(R Z6951 u104 104),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z344 103),Z4291,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1321,Z5342,Z1321,Z1321⟩,⟨(R (R Z2052 u39 39) u48 48),Z6436,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7162 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4565,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1427 12),Z5586,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2325 109),(R Z6624 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,(R (R Z7376 u64 64) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z968,(R Z4814 u72 72),Z968,Z968⟩,⟨(R u29 Z1567 29),(R Z6000 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3696,(R Z7629 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R Z7731 u64 64),(R u65 Z25 65)⟩,⟨Z999,(R Z4849 u72 72),Z999,Z999⟩,⟨(R Z1654 u88 88),Z6048,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2705,Z6842,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z195 1),Z4136,(R Z7830 u44 44),(R u1 Z195 1)⟩,⟨Z1191,Z5202,Z1191,Z1191⟩,⟨(R Z1867 u104 104),(R Z6262 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u60 Z2961 60),(R Z7014 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4370,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5417,Z1356,Z1356⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6532 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3234 u64 64),(R (R Z7265 u44 44) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4732,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),Z5662,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z6670 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3524,(R Z7500 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R Z7752 u44 44),(R u1 Z43 1)⟩,⟨Z1025,Z5058,Z1025,Z1025⟩,⟨Z1750,Z6088,Z1750,Z1750⟩,⟨Z2768,(R Z6863 u44 44),Z2768,Z2768⟩⟩,⟨⟨Z265,Z4194,Z265,Z265⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5247,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1943,Z6362,Z1943,Z1943⟩,⟨(R u60 Z3007 60),Z7082,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u12 Z513 12),Z4427,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1392,Z5472,Z1392,Z1392⟩,⟨Z2223,(R Z6566 u64 64),Z2223,Z2223⟩,⟨Z3321,Z7314,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4771 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5724,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),Z6720,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R Z7546 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3991 u72 72),(R Z7780 u44 44),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z5090,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z6154,Z1799,Z1799⟩,⟨(R u56 Z2796 56),Z6903,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z298,Z4248,Z298,Z298⟩,⟨(R u29 Z1255 29),Z5283,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z6412,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3051,(R Z7129 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z559 u76 76),Z4515,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1412,Z5536,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6598 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3384,(R Z7355 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z929,(R Z4797 u72 72),Z929,Z929⟩,⟨(R u93 Z1533 93),Z5966,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),Z6766,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3653,(R Z7604 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4016 u72 72),(R (R Z7807 u64 64) u104 104),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z5139,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1839 u44 44),Z6212,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6955,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z354,Z4312,Z354,Z354⟩,⟨Z1328,Z5357,Z1328,Z1328⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6494,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7181 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4583,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5598,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2338 45),(R Z6632 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,(R Z7381 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z979,(R Z4820 u72 72),Z979,Z979⟩,⟨(R u93 Z1581 93),Z6008,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2626,Z6809,Z2626,Z2626⟩,⟨Z3721,Z7691,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,Z7738,(R u65 Z29 65)⟩,⟨Z1003,(R Z4858 u72 72),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6060,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),(R Z6848 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4147,Z7835,(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),Z5213,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z1879 45),Z6272,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u106 Z2982 106),(R Z7018 u44 44),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z460 12),Z4382,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨Z2189,(R Z6540 u104 104),Z2189,Z2189⟩,⟨(R Z3258 u111 111),(R (R Z7271 u64 64) u104 104),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4754 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1489 93),Z5671,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6678,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,Z7520,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7761,(R u65 Z63 65)⟩,⟨Z1035,Z5064,Z1035,Z1035⟩,⟨(R u106 Z1755 106),Z6106,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2778,(R (R Z6868 u44 44) u64 64),Z2778,Z2778⟩⟩,⟨⟨Z270,Z4202,Z270,Z270⟩,⟨(R u24 Z1212 24),Z5256,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1948,Z6377,Z1948,Z1948⟩,⟨Z3037,(R Z7088 u44 44),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z521 12),Z4467,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1396,Z5498,Z1396,Z1396⟩,⟨Z2230,(R Z6574 u44 44),Z2230,Z2230⟩,⟨Z3335,(R Z7319 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z883,(R Z4775 u72 72),Z883,Z883⟩,⟨(R u29 Z1505 29),Z5755,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),Z6726,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7555,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3996 u72 72),(R Z7790 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z1096 24),Z5096,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1815,Z6178,Z1815,Z1815⟩,⟨(R u103 Z2830 103),Z6911,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z321,Z4256,Z321,Z321⟩,⟨(R u93 Z1286 93),Z5313,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z6420 u104 104),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u60 Z3067 60),(R Z7138 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4531,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1417 60),Z5545,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),(R Z6606 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3417,(R Z7362 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z934,(R Z4801 u72 72),Z934,Z934⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨(R u49 Z2590 49),(R Z6771 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3671,(R (R Z7611 u64 64) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4043 u72 72),(R (R Z7811 u64 64) u104 104),(R u12 Z158 12)⟩,⟨Z1146,Z5151,Z1146,Z1146⟩,⟨Z1846,Z6224,Z1846,Z1846⟩,⟨Z2916,(R Z6984 u104 104),Z2916,Z2916⟩⟩,⟨⟨Z360,Z4319,Z360,Z360⟩,⟨Z1336,Z5364,Z1336,Z1336⟩,⟨(R u109 Z2128 109),(R Z6502 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3181 u64 64),(R Z7219 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z688,Z4588,Z688,Z688⟩,⟨Z1450,Z5608,Z1450,Z1450⟩,⟨(R u45 Z2398 45),(R Z6644 u44 44),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3467,Z7390,Z3467,Z3467⟩⟩,⟨⟨Z986,(R Z4827 u72 72),Z986,Z986⟩,⟨(R u93 Z1591 93),Z6016,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6813,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,⟨Z3735,(R Z7704 u64 64),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36506 ok36506)
