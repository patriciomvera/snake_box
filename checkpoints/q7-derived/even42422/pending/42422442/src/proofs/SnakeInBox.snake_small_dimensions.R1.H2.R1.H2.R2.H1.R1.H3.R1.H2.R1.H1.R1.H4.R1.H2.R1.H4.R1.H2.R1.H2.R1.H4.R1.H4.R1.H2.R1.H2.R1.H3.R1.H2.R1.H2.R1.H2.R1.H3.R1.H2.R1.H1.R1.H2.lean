import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s21546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379454313390888255504) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1130493676355878932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 936857580050448454) (lf 59928820162629) (lf 59928820162629)) (lf 2007157)) (node (node (lf 22541129293831) (lf 963857187447767070) (lf 22541129293831) (lf 22541129293831)) (node (lf 12148170899) (lf 16510050422) (lf 12148170899) (lf 12148170899)) (lf 48933972254741) (lf 3375389)) (node (node (lf 783713206245908614) (lf 810742499248603180) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564851) (lf 882780299661443080) (lf 1564851) (lf 1564851)) (lf 6376054815) (lf 3375457)) (node (node (lf 1237141) (lf 112156629106752) (lf 1237141) (lf 1237141)) (node (lf 8412670170696942895236) (lf 747687704002871332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 963877533915988008))) (node (node (node (lf 1335435) (lf 7822239221555506102288) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 1130493676490096662) (lf 128104447385737) (lf 128104447385737)) (lf 130306155323533) (lf 16577781975)) (node (node (lf 110512261177481) (lf 10603986974) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702322573477) (lf 138001863344196) (lf 134702322573477) (lf 134702322573477)) (lf 52232775720983) (lf 3309863)) (node (node (lf 9731940489) (lf 11543740460) (lf 9731940489) (lf 9731940489)) (node (lf 4094074925) (lf 1062926485121859596) (lf 4094074925) (lf 4094074925)) (lf 1876131) (lf 3195245)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 1107975676206186532) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15638241449) (lf 13087637548))) (node (node (node (lf 10000343173) (lf 954842294161932304) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1130512369127571492) (lf 59926403915789) (lf 59926403915789)) (lf 7449665551) (lf 1711436586065690684)) (node (node (lf 3020005381) (lf 7527082322370501181480) (lf 3020005381) (lf 3020005381)) (node (lf 65424767508503) (lf 1062963869524000848) (lf 65424767508503) (lf 65424767508503)) (lf 1108007568553853078) (lf 3408193)) (node (node (lf 5704687637) (lf 819754094670823476) (lf 5704687637) (lf 5704687637)) (node (lf 12819226783) (lf 108861181181966) (lf 12819226783) (lf 12819226783)) (lf 7315693637) (lf 3539325)) (node (node (lf 29140078370853) (lf 1269883) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 13959299128) (lf 48933166948361) (lf 48933166948361)) (lf 13429720636300764741676) (lf 116559171977280))) (node (node (node (lf 2617368583) (lf 774706005648179230) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 13154607172) (lf 61026049777679) (lf 61026049777679)) (lf 14027432081) (lf 3178761)) (node (node (lf 25840603766799) (lf 112161460944936) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953542185) (lf 78074452492296) (lf 35737953542185) (lf 35737953542185)) (lf 1827019) (lf 3391821)) (node (node (lf 10256777044239291965446) (lf 900819985864589366) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 7305649325995941199894) (lf 1613893) (lf 1613893)) (lf 7449944167) (lf 756694358199435294)) (node (node (lf 1368103) (lf 1130537656016338952) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 127557308317776) (lf 128106595131529) (lf 128106595131529)) (lf 16040960209) (lf 963886879429279828)))) (node (node (node (node (lf 548871) (lf 7379472327789397770256) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 16845537300) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531386436) (lf 1044949469739286608) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 68727329300533)) (node (node (lf 79791760605864921497911300) (lf 7527172388865490616350) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308920467) (lf 108862053597240) (lf 16308920467) (lf 16308920467)) (lf 117112149942421) (lf 3490077)) (node (node (lf 44531361898509) (lf 94566322012204) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466539) (lf 8560181037701221892104) (lf 1466539) (lf 1466539)) (lf 1585320401457315920) (lf 3514795)) (node (node (lf 10067542152) (lf 117654187327552) (lf 10067542152) (lf 10067542152)) (node (lf 4899528711) (lf 114360215797796) (lf 4899528711) (lf 4899528711)) (lf 1621353597059760168) (lf 783720904101576748))) (node (node (node (lf 1089541) (lf 918813493921579024) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 85222217941014) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8707854109071898132676) (lf 1112522164304265398)) (node (node (lf 2885787659) (lf 7527046293573482151976) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460757) (lf 1130537660042870852) (lf 134702859460757) (lf 134702859460757)) (lf 65426780905495) (lf 3457325)) (node (node (lf 936828446616682632) (lf 819750796135940142) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389107757) (lf 82472901722126) (lf 8389107757) (lf 8389107757)) (lf 1892515) (lf 3285391)) (node (node (lf 1302673) (lf 13422788680) (lf 1302673) (lf 1302673)) (node (lf 57729259987013) (lf 114360350015526) (lf 57729259987013) (lf 57729259987013)) (lf 15638012073) (lf 918841538044854318))) (node (node (node (lf 11074117765) (lf 9664692240) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 11141341222) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1712209) (lf 3219847)) (node (node (lf 112709673787531) (lf 819747497601056808) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 127553751547992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332287332425) (lf 3522881)) (node (node (lf 117110136283283) (lf 12080119860) (lf 117110136283283) (lf 117110136283283)) (node (lf 175926223028284) (lf 891790797451083790) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 756694357259911184)) (node (node (lf 95119098552453) (lf 1130493675550572552) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 15972810808) (lf 57729796874249) (lf 57729796874249)) (lf 15906676941) (lf 8322023459))) (node (node (node (lf 9597689991) (lf 810734798640676894) (lf 9597689991) (lf 9597689991)) (node (lf 131404458746023) (lf 13959913552) (lf 131404458746023) (lf 131404458746023)) (lf 5839167571) (lf 3326217)) (node (node (lf 2080497675) (lf 963862685677174824) (lf 2080497675) (lf 2080497675)) (node (lf 499763) (lf 7674593206973476683784) (lf 499763) (lf 499763)) (lf 2056403) (lf 3457359)) (node (node (lf 10671546503) (lf 12214337590) (lf 10671546503) (lf 10671546503)) (node (lf 97926681079912863791333380) (lf 10066788374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927751) (lf 774711505823563816)) (node (node (lf 100617059377319) (lf 10403020812) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560226109437932765320) (lf 135255768875116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941737) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 6715398548333900709904) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 1130512368053829652) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082829) (lf 1107999865461997648) (lf 114912724082829) (lf 114912724082829)) (lf 16443547861)) (node (node (lf 9731907719) (lf 7822338308443889827870) (lf 9731907719) (lf 9731907719)) (node (lf 64324987412501) (lf 16845045816) (lf 64324987412501) (lf 64324987412501)) (lf 1098999269653364932) (lf 3440927)) (node (node (lf 1225023080250851340) (lf 109962706092076) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2056363) (lf 78074720927756) (lf 2056363) (lf 2056363)) (lf 843877) (lf 3309923)) (node (node (lf 19059081228) (lf 786496) (lf 19059081228) (lf 19059081228)) (node (lf 127008023060679) (lf 130852890460196) (lf 127008023060679) (lf 127008023060679)) (lf 1621353596925313064) (lf 94568939257900))) (node (node (node (lf 4630585349) (lf 7527172381168909221904) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 137998776336406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8707854107422429315212) (lf 2007273)) (node (node (lf 13624270987) (lf 94569274638376) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319574676) (lf 138001997561926) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 118211661586583) (lf 3359031)) (node (node (lf 12013707411) (lf 109962840309806) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 7305649321597894688782) (lf 1564735) (lf 1564735)) (lf 1990819) (lf 3187075)) (node (node (lf 319523) (lf 13690994764) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 134151559610406) (lf 44535120453641) (lf 44535120453641)) (lf 7315742763) (lf 107214464090164))) (node (node (node (lf 13221798021) (lf 7895963155152276619294) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1130511269750145062) (lf 130303739076749) (lf 130303739076749)) (lf 6510223433) (lf 3293443)) (node (node (lf 112711552868493) (lf 7527172394363048755240) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974220161190) (lf 138005084799064) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1549291054346960968) (lf 3260741)) (node (node (lf 954862087049461892) (lf 109963242962996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 565315) (lf 90169885884436) (lf 565315) (lf 565315)) (lf 16443613413) (lf 819744752043212816)) (node (node (lf 99517413499013) (lf 137997836550152) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 114362363281476) (lf 114912455614661) (lf 114912455614661)) (lf 1067481769849749676) (lf 918844288233209928))) (node (node (node (lf 10134610055) (lf 98966650126366) (lf 10134610055) (lf 10134610055)) (node (lf 1071952929991475342) (lf 15570526312) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 16309215443) (lf 3457297)) (node (node (lf 96216999387275) (lf 11275305000) (lf 96216999387275) (lf 96216999387275)) (node (lf 516139) (lf 108860778528776) (lf 516139) (lf 516139)) (lf 9224371956932425629850) (lf 3277145)) (node (node (lf 14429642887) (lf 112162400469046) (lf 14429642887) (lf 14429642887)) (node (lf 112713432342661) (lf 10067050518) (lf 112713432342661) (lf 112713432342661)) (lf 6912794663) (lf 92369916002344)) (node (node (lf 127005875314855) (lf 137998105247756) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 114355115524152) (lf 1663051) (lf 1663051)) (lf 130857723298000) (lf 786499)))) (node (node (node (node (lf 1204359) (lf 7379508356586416799760) (lf 1204359) (lf 1204359)) (node (lf 10920724715757726105608) (lf 1130533258775068692) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 121510062301381) (lf 2023543)) (node (node (lf 11342520453) (lf 954849990743326750) (lf 11342520453) (lf 11342520453)) (node (lf 64324987297813) (lf 891820488761327684) (lf 64324987297813) (lf 64324987297813)) (lf 9003002017000365523092) (lf 3309861)) (node (node (lf 9731956877) (lf 112161729380396) (lf 9731956877) (lf 9731956877)) (node (lf 4362575925) (lf 114358605185036) (lf 4362575925) (lf 4362575925)) (lf 1892581) (lf 3260777)) (node (node (lf 1302559) (lf 918844283468480584) (lf 1302559) (lf 1302559)) (node (lf 1035945575462789314) (lf 90165859516452) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638257865) (lf 94568939520044))) (node (node (node (lf 2483200005) (lf 109960827043856) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 11007123492) (lf 11745452171) (lf 11745452171)) (lf 5436399631) (lf 2056427)) (node (node (lf 1140957189) (lf 783718702461075496) (lf 1140957189) (lf 1140957189)) (node (lf 1499191) (lf 1130537660177088582) (lf 1499191) (lf 1499191)) (lf 1108007568553951430) (lf 3359035)) (node (node (lf 3556941843) (lf 117659421818926) (lf 3556941843) (lf 3556941843)) (node (lf 4228309023) (lf 9076536752677232869390) (lf 4228309023) (lf 4228309023)) (lf 7852597349) (lf 3416479)) (node (node (lf 1368227) (lf 14228095060) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 936839987864404006) (lf 48933703852101) (lf 48933703852101)) (lf 16040943819) (lf 900819991971561526))) (node (node (node (lf 1543577607) (lf 6641602572536254922782) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 137999850078246) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 53331750395921) (lf 3482023)) (node (node (lf 918828891648401546) (lf 109962437656616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653868811560468630) (lf 1130537662458789992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810635) (lf 3211591)) (node (node (lf 47832446984199) (lf 116560312827956) (lf 47832446984199) (lf 47832446984199)) (node (lf 1614019) (lf 9932832788) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 954870333050617872)) (node (node (lf 8412526040113757855906) (lf 137997836812296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614601) (lf 114362497499206) (lf 114912455614601) (lf 114912455614601)) (lf 16040911023) (lf 112161125564492))) (node (node (node (lf 13355901063) (lf 100066161770526) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 15973179502) (lf 1466419) (lf 1466419)) (lf 1744981) (lf 3162391)) (node (node (lf 96217938911367) (lf 7379508371979579588652) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548467) (lf 134149546344456) (lf 1548467) (lf 1548467)) (lf 6510338135) (lf 3391835)) (node (node (lf 100615985488007) (lf 918844280247222336) (lf 100615985488007) (lf 100615985488007)) (node (lf 117111747289221) (lf 134150485868566) (lf 117111747289221) (lf 117111747289221)) (lf 16577847527) (lf 918841537642201128)) (node (node (lf 6715398561535624495238) (lf 10403037198) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772262603) (lf 8560226106682844512324) (lf 15772262603) (lf 15772262603)) (lf 16443662515) (lf 711647910256951312))))) (node (node (node (node (node (lf 155653) (lf 7527028265980833103888) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 747682760227078164) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 8560226107782356140102) (lf 44535388872717) (lf 44535388872717)) (lf 68727329415253)) (node (node (lf 40133315338247) (lf 86867861569566) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308936883) (lf 16846340214) (lf 16308936883) (lf 16308936883)) (lf 64327403610133) (lf 3391773)) (node (node (lf 783713206178758790) (lf 98967589650476) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564843) (lf 8560172030501967134728) (lf 1564843) (lf 1564843)) (lf 778271) (lf 3408225)) (node (node (lf 10134659209) (lf 112158508154944) (lf 10134659209) (lf 10134659209)) (node (lf 8412670172895966150788) (lf 11006312484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 92369916264488))) (node (node (node (lf 1597579) (lf 7896026197850478526480) (lf 1597579) (lf 1597579)) (node (lf 92919873962120) (lf 1130494776001740822) (lf 92919873962120) (lf 92919873962120)) (lf 130306960629957) (lf 16577781943)) (node (node (lf 13490266249) (lf 10604216350) (lf 13490266249) (lf 13490266249)) (node (lf 134702322573461) (lf 1044942876092203076) (lf 134702322573461) (lf 134702322573461)) (lf 65426915254343) (lf 3326247)) (node (node (lf 114908697043081) (lf 810743596881182766) (lf 114908697043081) (lf 114908697043081)) (node (lf 499765) (lf 6051198666989325418510) (lf 499765) (lf 499765)) (lf 1925351) (lf 3244397)) (node (node (lf 12819095695) (lf 963880279742267464) (lf 12819095695) (lf 12819095695)) (node (lf 1646665) (lf 11140530214) (lf 1646665) (lf 1646665)) (lf 15638241449) (lf 878300895061114926))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 137999715860516) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12322920488879407054918) (lf 3162371)) (node (node (lf 5167751181) (lf 7822230227550390878248) (lf 5167751181) (lf 5167751181)) (node (lf 65424633159703) (lf 1130533262801600592) (lf 65424633159703) (lf 65424633159703)) (lf 53332287348821) (lf 3440961)) (node (node (lf 10182981059645083369476) (lf 100067638165556) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1441187619047702584) (lf 114358739402766) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 1130480481410842632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 720952) (lf 57729259970569) (lf 57729259970569)) (lf 15906726093) (lf 116561319460928))) (node (node (node (lf 2617434119) (lf 94568603549726) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 16845930564) (lf 96218744414351) (lf 96218744414351)) (lf 14027399313) (lf 3211529)) (node (node (lf 2080514063) (lf 7896161319033439420456) (lf 2080514063) (lf 2080514063)) (node (lf 1405154423445291048) (lf 90169080578056) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 2056415) (lf 3457357)) (node (node (lf 10671546515) (lf 918834384642506806) (lf 10671546515) (lf 10671546515)) (node (lf 46734412161093) (lf 738672808166719510) (lf 46734412161093) (lf 46734412161093)) (lf 7986815079) (lf 774708756708950046)) (node (node (lf 30239724216359) (lf 1130538755527983112) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 15570108504) (lf 128107132035209) (lf 128107132035209)) (lf 1958121) (lf 963886881576763476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194185559232315408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 85222083723284) (lf 31338833174537) (lf 31338833174537)) (node (lf 12248998395249496195084) (lf 1062963868517204048) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 68727329169461)) (node (node (lf 9740205152082650513412) (lf 7896107270340352737310) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 138001997414456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134705007206597) (lf 3522845)) (node (node (lf 44531361898505) (lf 11543248940) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466523) (lf 936823495189987336) (lf 1466523) (lf 1466523)) (lf 193520556818520) (lf 3539297)) (node (node (lf 1302683) (lf 117656066375744) (lf 1302683) (lf 1302683)) (node (lf 6912925767) (lf 11006574628) (lf 6912925767) (lf 6912925767)) (lf 13282128667113555558440) (lf 878297596391964716))) (node (node (node (lf 872488965) (lf 954842291477413904) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 137998776074262) (lf 127554691580040) (lf 127554691580040)) (lf 8117504253868195217548) (lf 2023669)) (node (node (lf 9597722763) (lf 7822194198753371848744) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 1130538759554515012) (lf 134702322458773) (lf 134702322458773)) (lf 103367511432038939215151174) (lf 3506477)) (node (node (lf 1204243) (lf 100067235512366) (lf 1204243) (lf 1204243)) (node (lf 1024061) (lf 90169483231246) (lf 1024061) (lf 1024061)) (lf 1925315) (lf 3482023)) (node (node (lf 1294480) (lf 954875279510765644) (lf 1294480) (lf 1294480)) (node (lf 40136939708425) (lf 11140792358) (lf 40136939708425) (lf 40136939708425)) (lf 15638012073) (lf 11678277678))) (node (node (node (lf 13221601413) (lf 6715371534432717832222) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 16845684774) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 5436448841) (lf 3227907)) (node (node (lf 112711552835723) (lf 819747499480105000) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418983) (lf 138004279394392) (lf 135801968418983) (lf 135801968418983)) (lf 12691792317210438565960) (lf 3547567)) (node (node (lf 12147925125) (lf 7527172400960118521908) (lf 12147925125) (lf 12147925125)) (node (lf 175926223028280) (lf 1071934784022446094) (lf 175926223028280) (lf 175926223028280)) (lf 16443580645) (lf 878297594512916496)) (node (node (lf 125905692598437) (lf 1130494775062216712) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 16375513144) (lf 57730333745161) (lf 57730333745161)) (lf 15906676909) (lf 10939760704))) (node (node (node (lf 10134560903) (lf 7379508364282998194206) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 16846028880) (lf 131403384938639) (lf 131403384938639)) (lf 14430150867) (lf 3178765)) (node (node (lf 25840603750407) (lf 117659019165736) (lf 25840603750407) (lf 25840603750407)) (node (lf 499755) (lf 747672310840082440) (lf 499755) (lf 499755)) (lf 1728667) (lf 3359063)) (node (node (lf 12282224791) (lf 7527172402059630149686) (lf 12282224791) (lf 12282224791)) (node (lf 97926681115941660810297348) (lf 107762206408726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927719) (lf 783718705078321192)) (node (node (lf 96218610196615) (lf 16845471756) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044945627757707400) (lf 936856480001851448) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906709713) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 7822203192758487072784) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 1130517865612050452) (lf 57728185999397) (lf 57728185999397)) (lf 130305886871749) (lf 16443547829)) (node (node (lf 11342520455) (lf 7896125284738862252062) (lf 11342520455) (lf 11342520455)) (node (lf 31339638464533) (lf 138004279394360) (lf 31339638464533) (lf 31339638464533)) (lf 990909030104334484) (lf 3473695)) (node (node (lf 1225023080250851336) (lf 7822338316140471222316) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2056347) (lf 90169349013516) (lf 2056347) (lf 2056347)) (lf 827427) (lf 3342691)) (node (node (lf 19059408916) (lf 1015872) (lf 19059408916) (lf 19059408916)) (node (lf 118210990497927) (lf 134151425392676) (lf 118210990497927) (lf 118210990497927)) (lf 1908967) (lf 900814494413422636))) (node (node (node (lf 1409392645) (lf 7822320286348798918672) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 1130531059885998102) (lf 11745468587) (lf 11745468587)) (lf 8707854109071898083468) (lf 16510779624)) (node (node (lf 7453250302387237781643) (lf 6641611585233067819048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 1044943975603830854) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 135804653068487) (lf 3424567)) (node (node (lf 14161207443) (lf 918829987938271278) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 738668410120208398) (lf 4362592311) (lf 4362592311)) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 352291) (lf 13691224140) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 135251071254566) (lf 57730333745223) (lf 57730333745223)) (lf 16040960235) (lf 12080021539))) (node (node (node (lf 7231862348606289805445) (lf 756691605259616286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 891803996086911014) (lf 846771849111306380) (lf 846771849111306380)) (lf 5436416017) (lf 3326211)) (node (node (lf 112711552835717) (lf 7822320299542938452008) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161174) (lf 138005219033176) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1558312547588390986) (lf 3293509)) (node (node (lf 1237015) (lf 918833286473154612) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 738671706507608084) (lf 581699) (lf 581699)) (lf 15906676933) (lf 89619861864464)) (node (node (lf 125906229502117) (lf 1130511267736879112) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 13154058308) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 13423370312))) (node (node (node (lf 11208351879) (lf 7379517371482252951582) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 16846225512) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14430134419) (lf 3522833)) (node (node (lf 96216999387271) (lf 783720901484331052) (lf 96216999387271) (lf 96216999387271)) (node (lf 417835) (lf 114358336749576) (lf 417835) (lf 417835)) (lf 14832804045) (lf 3293529)) (node (node (lf 14429905047) (lf 116560447045686) (lf 14429905047) (lf 14429905047)) (node (lf 125908377215173) (lf 127553416003606) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 900812295390167080)) (node (node (lf 100617059360903) (lf 1130531059214909452) (lf 100617059360903) (lf 100617059360903)) (node (lf 630859) (lf 1044949469739221048) (lf 630859) (lf 630859)) (lf 7986913395) (lf 1597536)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 1130534358286712852) (lf 92919941079177) (lf 92919941079177)) (lf 130306155323589) (lf 65427854778423)) (node (node (lf 13490004101) (lf 116558836432926) (lf 13490004101) (lf 13490004101)) (node (lf 93089501971846011145191444) (lf 1130512371275055172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1098999269653250196) (lf 3326245)) (node (node (lf 9731956873) (lf 116559775957036) (lf 9731956873) (lf 9731956873)) (node (lf 4362575917) (lf 9395961868) (lf 4362575917) (lf 4362575917)) (lf 1925349) (lf 3309929)) (node (node (lf 1288081174635470870) (lf 112163608428616) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 963880284776317062) (lf 1044925280483213348) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257833) (lf 107213927219244))) (node (node (node (lf 4630683653) (lf 7822338300747308433424) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 16845668388) (lf 15772016811) (lf 15772016811)) (lf 7449747471) (lf 1711436586065756268)) (node (node (lf 3020038157) (lf 95668786282536) (lf 3020038157) (lf 3020038157)) (node (lf 31339772796951) (lf 1130538759688732742) (lf 31339772796951) (lf 31339772796951)) (lf 999917328870719638) (lf 3391803)) (node (node (lf 5704425491) (lf 11677728814) (lf 5704425491) (lf 5704425491)) (node (lf 4228243487) (lf 91268994875406) (lf 4228243487) (lf 4228243487)) (lf 7047258181) (lf 3441021)) (node (node (lf 1400995) (lf 14362083414) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 8560226090190170095654) (lf 57729796874309) (lf 57729796874309)) (lf 9224444023324234301610) (lf 963870386754863158))) (node (node (node (lf 2617319431) (lf 774706001621647390) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 1130531060959739942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53331750363153) (lf 3514795)) (node (node (lf 918828891447050372) (lf 7822338313941447966760) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558581) (lf 1130537662727225452) (lf 35737953558581) (lf 35737953558581)) (lf 2056413) (lf 3260743)) (node (node (lf 10256632915856606773254) (lf 117659824472116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1630403) (lf 936830092259754004) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 107212048171024)) (node (node (lf 8412490009117514285188) (lf 1130531058946473992) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 13288276038) (lf 128106595147913) (lf 128106595147913)) (lf 131407344877742) (lf 112163273048140))) (node (node (node (lf 13356032135) (lf 900806791725056030) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 16846274670) (lf 3691421747) (lf 3691421747)) (lf 46734814781461) (lf 3277079)) (node (node (lf 711647915559436422) (lf 7527082324569524437036) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1548459) (lf 74772696727560) (lf 1548459) (lf 1548459)) (lf 794719) (lf 3473755)) (node (node (lf 118209782210711) (lf 109959484866624) (lf 118209782210711) (lf 118209782210711)) (node (lf 8412670172896167502018) (lf 135249997512726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 954855490918711336)) (node (node (lf 8486322024707362447522) (lf 16845488142) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758980235) (lf 1044942872669519940) (lf 13758980235) (lf 13758980235)) (lf 16577880275) (lf 7379409277394614468624))))) (node (node (node (node (node (lf 155655) (lf 7822176171160722800656) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 1130494775867523092) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 1044943972181147718) (lf 59928820162573) (lf 59928820162573)) (lf 68727329415221)) (node (node (lf 40134926016521) (lf 86869740617758) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388627) (lf 107762541953080) (lf 12282388627) (lf 12282388627)) (lf 64327135043605) (lf 3440925)) (node (node (lf 1187857) (lf 819749698503360556) (lf 1187857) (lf 1187857)) (node (lf 1564827) (lf 7674737322161552801800) (lf 1564827) (lf 1564827)) (lf 14967038111) (lf 3473761)) (node (node (lf 1237129) (lf 13690830912) (lf 1237129) (lf 1237129)) (node (lf 1630279) (lf 107763145932836) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 107213658783784))) (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (node (lf 127554691580068) (lf 10403102742) (lf 127554691580068) (lf 127554691580068)) (lf 121509793800333) (lf 16577650871)) (node (node (lf 7379454313395251101828) (lf 6641602578033813061672) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915996881045) (lf 1130531062973005892) (lf 103915996881045) (lf 103915996881045)) (lf 48934106488855) (lf 3457321)) (node (node (lf 14026940557) (lf 98967723868206) (lf 14026940557) (lf 14026940557)) (node (lf 8389107765) (lf 81373390077966) (lf 8389107765) (lf 8389107765)) (lf 1990887) (lf 3309933)) (node (node (lf 14966579343) (lf 117661166649416) (lf 14966579343) (lf 14966579343)) (node (lf 44535120453701) (lf 107763280150566) (lf 44535120453701) (lf 44535120453701)) (lf 1908937) (lf 95668450885678))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 1130537657895387172) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12322848423588385046542) (lf 3187075)) (node (node (lf 81000834017446539126980612) (lf 7896017203845363302440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93694038668630720082395158) (lf 1130537660848177232) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 48934106603593) (lf 3473729)) (node (node (lf 12147925139) (lf 98962489475124) (lf 12147925139) (lf 12147925139)) (node (lf 1441187619047702584) (lf 9530179598) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549) (lf 94568939282476)) (node (node (lf 88255274414891845003001860) (lf 1130484879457419272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333810761) (lf 15570108472) (lf 57730333810761) (lf 57730333810761)) (lf 15906726061) (lf 10939531328))) (node (node (node (lf 4764917767) (lf 783713204902936606) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 13288824902) (lf 131403384971431) (lf 131403384971431)) (lf 114912656949392) (lf 3260681)) (node (node (lf 3154255887) (lf 954855486422417448) (lf 3154255887) (lf 3154255887)) (node (lf 1405158271937331240) (lf 738665111585325064) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1826971) (lf 3490125)) (node (node (lf 12282159251) (lf 954863182198341686) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115943860034904130) (lf 9076536757075279380502) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7047274567) (lf 954870333990141982)) (node (node (lf 88859811084653856798556166) (lf 1130484879725854732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747652) (lf 16509747288) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040927441) (lf 116561319559252)))) (node (node (node (node (lf 1106053) (lf 774698309066784784) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 137998641856532) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124497688531386380) (lf 1071971067906162768) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443662549)) (node (node (lf 9740205152083120300038) (lf 900806795214782494) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1482805) (lf 114359611818040) (lf 1482805) (lf 1482805)) (lf 121510330671253) (lf 3359007)) (node (node (lf 44531361882121) (lf 7527172396562072010796) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056371) (lf 8560226073697495678984) (lf 2056371) (lf 2056371)) (lf 193520556818512) (lf 3162467)) (node (node (lf 1269907) (lf 14362001472) (lf 1269907) (lf 1269907)) (node (lf 5839052807) (lf 127554355527716) (lf 5839052807) (lf 5839052807)) (lf 13282128667113555558440) (lf 810742501865848876))) (node (node (node (lf 1409359877) (lf 79173159223312) (lf 1409359877) (lf 1409359877)) (node (lf 127554691563656) (lf 1130511268676403222) (lf 127554691563656) (lf 127554691563656)) (lf 8707800064226900869260) (lf 16577896681)) (node (node (lf 13624254603) (lf 774711501327269928) (lf 13624254603) (lf 13624254603)) (node (lf 846776247694688404) (lf 1130517868967493702) (lf 846776247694688404) (lf 846776247694688404)) (lf 103366625961301253300994070) (lf 3277107)) (node (node (lf 1543675923) (lf 95663954591790) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 738668407972724750) (lf 12685058221) (lf 12685058221)) (lf 1925283) (lf 3252619)) (node (node (lf 1335331) (lf 116561923440716) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 127554489745446) (lf 48933703852103) (lf 48933703852103)) (lf 7449976939) (lf 819754099167117364))) (node (node (node (lf 11074183301) (lf 7379454321087469649950) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 91269867438118) (lf 103915460010125) (lf 103915460010125)) (lf 6510223437) (lf 3260675)) (node (node (lf 95117487743109) (lf 92365419708456) (lf 95117487743109) (lf 95117487743109)) (node (lf 135801968320663) (lf 138004547862616) (lf 135801968320663) (lf 135801968320663)) (lf 1549287205854937160) (lf 3178821)) (node (node (lf 14295408773) (lf 7822320306140008218676) (lf 14295408773) (lf 14295408773)) (node (lf 175926223011896) (lf 6051207677487115059220) (lf 175926223011896) (lf 175926223011896)) (lf 15638241477) (lf 810737552788455440)) (node (node (lf 99517145063557) (lf 10402988040) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135164195684672269221896) (lf 16509747256) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906480301) (lf 524323))) (node (node (node (lf 11208302727) (lf 7527082316872943042590) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 1269848) (lf 855780147877691534) (lf 855780147877691534)) (lf 16309199059) (lf 3293453)) (node (node (lf 2080497671) (lf 92367299018792) (lf 2080497671) (lf 2080497671)) (node (lf 1007677) (lf 9127264264) (lf 1007677) (lf 1007677)) (lf 2056395) (lf 3178841)) (node (node (lf 14429708439) (lf 109963377180726) (lf 14429708439) (lf 14429708439)) (node (lf 117111747322053) (lf 108861718052886) (lf 117111747322053) (lf 117111747322053)) (lf 7986798663) (lf 810740302842593320)) (node (node (lf 127005338443943) (lf 85221546852364) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044949476249747592) (lf 107758045659192) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941713) (lf 786467)))) (node (node (node (node (lf 1597573) (lf 95667175669776) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 137998642118676) (lf 57727112224777) (lf 57727112224777)) (lf 112713566560397) (lf 16443416757)) (node (node (lf 13490004103) (lf 918821193724297246) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864357) (lf 138005084799032) (lf 64325255864357) (lf 64325255864357)) (lf 1098999269653364884) (lf 3178789)) (node (node (lf 1225023080250834952) (lf 7896125292435443646508) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9224227824150015983770) (lf 91268860657676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 876579) (lf 3178857)) (node (node (lf 19059408908) (lf 7822338331533634011208) (lf 19059408908) (lf 19059408908)) (node (lf 127007083520135) (lf 135250937036836) (lf 127007083520135) (lf 127007083520135)) (lf 15638257865) (lf 918828892922937388))) (node (node (node (lf 2483134469) (lf 7896107262643771342864) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 1130537656955863062) (lf 11611234443) (lf 11611234443)) (lf 5436432399) (lf 1024123)) (node (node (lf 1155085) (lf 7822203205952626606120) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 1130531063107223622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 122609976533143) (lf 3178809)) (node (node (lf 7748434236364146507923) (lf 112161863598126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592303) (lf 8560027918612425900046) (lf 4362592303) (lf 4362592303)) (lf 1876069) (lf 3375485)) (node (node (lf 417827) (lf 963886876812034132) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 936839987327336486) (lf 48933166964745) (lf 48933166964745)) (lf 15906726091) (lf 12080930868))) (node (node (node (lf 1105927) (lf 92369580261406) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 1130512369261789222) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510223377) (lf 3350935)) (node (node (lf 774698310208405636) (lf 7896107275837910876200) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107986125593821334) (lf 1130533264412213352) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1827037) (lf 3342661)) (node (node (lf 47830836371475) (lf 918833288352202804) (lf 47830836371475) (lf 47830836371475)) (node (lf 614467) (lf 91269397528596) (lf 614467) (lf 614467)) (lf 15906676901) (lf 900799095143424016)) (node (node (lf 125905692565637) (lf 1130512367248523272) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 127556503011396) (lf 110514274869385) (lf 110514274869385)) (lf 7449927727) (lf 954875284275494988))) (node (node (node (lf 13355835527) (lf 7527091324072197799966) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 15838961772) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16309182611) (lf 3195157)) (node (node (lf 96217938927759) (lf 95669054717996) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104751533025017898) (lf 9127526408) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 14832795852) (lf 3342681)) (node (node (lf 100615985488019) (lf 12214599734) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111478853765) (lf 129752439291926) (lf 117111478853765) (lf 117111478853765)) (lf 15638257863) (lf 900827139132686376)) (node (node (lf 127005875364007) (lf 1130537656284774412) (lf 127005875364007) (lf 127005875364007)) (node (lf 876619) (lf 891820484265033796) (lf 876619) (lf 876619)) (lf 16577896691) (lf 1015875)))) (node (node (node (node (lf 1597575) (lf 7379517363785671557136) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 1130537656821645332) (lf 128104447402149) (lf 128104447402149)) (lf 114912724033677) (lf 16577880279)) (node (node (lf 11342585993) (lf 963857189998084126) (lf 11342585993) (lf 11342585993)) (node (lf 93091568025198314593337364) (lf 1130517868833275972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1761367) (lf 3162407)) (node (node (lf 114908697059465) (lf 117659287601196) (lf 114908697059465) (lf 114908697059465)) (node (lf 532541) (lf 882782498684698636) (lf 532541) (lf 532541)) (lf 1990885) (lf 3342697)) (node (node (lf 1288081174635470862) (lf 7896161336625625464904) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1035937878814244998) (lf 891802892078989348) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1908965) (lf 94568939749420))) (node (node (node (lf 4630814725) (lf 918813497142902800) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 137999715598372) (lf 1417261) (lf 1417261)) (lf 7449698375) (lf 14020088513050675347516)) (node (node (lf 5167521805) (lf 6715425583125804515368) (lf 5167521805) (lf 5167521805)) (node (lf 31339772698647) (lf 138002668650576) (lf 31339772698647) (lf 31339772698647)) (lf 1108007568553951382) (lf 3350935)) (node (node (lf 3556941829) (lf 11677958190) (lf 3556941829) (lf 3556941829)) (node (lf 12819292335) (lf 9529917454) (lf 12819292335) (lf 12819292335)) (lf 7047258149) (lf 3473789)) (node (node (lf 1466531) (lf 14362312790) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 13153894456) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 963877534855512118))) (node (node (node (lf 4764803079) (lf 7822194193255813709854) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 1269816) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14027432137) (lf 3547567)) (node (node (lf 918828891648401540) (lf 918826689403387944) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772813353) (lf 1130537662861443182) (lf 31339772813353) (lf 31339772813353)) (lf 1810587) (lf 3293511)) (node (node (lf 10256777044239291965458) (lf 12080382004) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1663171) (lf 90170020102166) (lf 1663171) (lf 1663171)) (lf 9003074085041038983332) (lf 89619862355984)) (node (node (lf 8412526037914533249156) (lf 1130533257969762312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035269) (lf 127556637229126) (lf 128107132035269) (lf 128107132035269)) (lf 16040960233) (lf 13690830915))) (node (node (node (lf 7305658333200028598407) (lf 918821190502973470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 16375832692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 64327135158293) (lf 3293463)) (node (node (lf 783705509597364358) (lf 7822230229749414133804) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1548443) (lf 7305793433487435923464) (lf 1548443) (lf 1548443)) (lf 6510338079) (lf 3490139)) (node (node (lf 118209782145159) (lf 13422362688) (lf 118209782145159) (lf 118209782145159)) (node (lf 7822338331541218279556) (lf 936831191771381782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 954870334661230632)) (node (node (lf 8486285992611741450374) (lf 85221681070094) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053954476615417994) (lf 1062957271447437380) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577880243) (lf 711647914283483152))))) (node (node (node (node (node (lf 286727) (lf 92368640737296) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 10403086356) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1071965570348023878) (lf 59928551661581) (lf 59928551661581)) (lf 68727329300565)) (node (node (lf 9740205138888510980100) (lf 10603724830) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308953267) (lf 138001863180344) (lf 16308953267) (lf 16308953267)) (lf 134704470319301) (lf 3473693)) (node (node (lf 9346855575561) (lf 94564442964012) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056383) (lf 891787498916200456) (lf 2056383) (lf 2056383)) (lf 14967029918) (lf 3490145)) (node (node (lf 1220745) (lf 14227767360) (lf 1220745) (lf 1220745)) (node (lf 5839069255) (lf 108862657576996) (lf 5839069255) (lf 5839069255)) (lf 1621353597059760200) (lf 92369916493864))) (node (node (node (lf 7158066364012550996100) (lf 900799095143661584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 16845553686) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 130305886822541) (lf 135805995245751)) (node (node (lf 1006739467) (lf 774711499179786280) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460773) (lf 1130534361507938372) (lf 134702859460773) (lf 134702859460773)) (lf 65426915254295) (lf 3326251)) (node (node (lf 14026940553) (lf 7896026214343152943150) (lf 14026940553) (lf 14026940553)) (node (lf 499757) (lf 6051207674188580175886) (lf 499757) (lf 499757)) (lf 1892547) (lf 3342701)) (node (node (lf 8191210140077751713934) (lf 13422559304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964805) (lf 108862791794726) (lf 48933166964805) (lf 48933166964805)) (lf 1908905) (lf 900815593925050414))) (node (node (node (lf 10000375941) (lf 9664462864) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 1130538757407031332) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12322920488879407022094) (lf 3195139)) (node (node (lf 95117487743115) (lf 810740298346299432) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407855654) (lf 1130538760359821392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332287348809) (lf 3506497)) (node (node (lf 14295408787) (lf 98964368523316) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047702584) (lf 127552879132686) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564517) (lf 107214463729699)) (node (node (lf 99517413531813) (lf 1130485978969063432) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852041) (lf 15838576696) (lf 48933703852041) (lf 48933703852041)) (lf 130307900154029) (lf 13087014976))) (node (node (node (lf 4765048839) (lf 95668115193886) (lf 4765048839) (lf 4765048839)) (node (lf 105015105872015) (lf 16845946950) (lf 105015105872015) (lf 105015105872015)) (lf 1728595) (lf 3293449)) (node (node (lf 25840603750411) (lf 116559507521576) (lf 25840603750411) (lf 25840603750411)) (node (lf 516157) (lf 91268592222216) (lf 516157) (lf 516157)) (lf 1728715) (lf 3359055)) (node (node (lf 14429642899) (lf 100062001102902) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 91269531746326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7047274535) (lf 107212987695134)) (node (node (lf 88859811120682653817520134) (lf 738675560435449868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936859236700815496) (lf 130857453863016) (lf 936859236700815496) (lf 936859236700815496)) (lf 1958097) (lf 14227767331)))) (node (node (node (node (lf 1138821) (lf 94567664025616) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1130511268542185492) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 1098992666073038928) (lf 114912724082885) (lf 114912724082885)) (lf 16443662517)) (node (node (lf 9740205152083120300036) (lf 109961766567966) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339638579237) (lf 10402594872) (lf 31339638579237) (lf 31339638579237)) (lf 134704470204565) (lf 3408159)) (node (node (lf 10035389073414974177288) (lf 7822320301741961707564) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1400987) (lf 1044909887320686600) (lf 1400987) (lf 1400987)) (lf 193520556769360) (lf 3228003)) (node (node (lf 1269899) (lf 8322285632) (lf 1269899) (lf 1269899)) (node (lf 98531217821732469624815622) (lf 129753378816036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1621353597059530792) (lf 819749701120606252))) (node (node (node (lf 2483101701) (lf 9664200720) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 1130512368188047382) (lf 3154485291) (lf 3154485291)) (lf 8707854109071898132620) (lf 2023657)) (node (node (lf 11476787339) (lf 774711503206318120) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574692) (lf 108862053744710) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 135804116164807) (lf 3424565)) (node (node (lf 10134659219) (lf 11677466670) (lf 10134659219) (lf 10134659219)) (node (lf 12685050028) (lf 7231862345302922264590) (lf 12685050028) (lf 12685050028)) (lf 1990851) (lf 3449251)) (node (node (lf 303139) (lf 963882478765523020) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 130853024677926) (lf 57729796874311) (lf 57729796874311)) (lf 7315742795) (lf 98966985769012))) (node (node (node (lf 13221666949) (lf 7527028273677414498334) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 882796796832153638) (lf 130304812884133) (lf 130304812884133)) (lf 5436448785) (lf 3285391)) (node (node (lf 112709673787525) (lf 11274813480) (lf 112709673787525) (lf 112709673787525)) (node (lf 855784546461073558) (lf 138004682096728) (lf 855784546461073558) (lf 855784546461073558)) (lf 1549291054346977352) (lf 3195205)) (node (node (lf 14295670933) (lf 7896107282434980642868) (lf 14295670933) (lf 14295670933)) (node (lf 1597507) (lf 82473304375316) (lf 1597507) (lf 1597507)) (lf 15638241445) (lf 878300893047848976)) (node (node (lf 125906229469349) (lf 16845438984) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877768) (lf 108864805060676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 130307497500845) (lf 1597504))) (node (node (node (lf 13355786375) (lf 810734802667208734) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 2056280) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14295916691) (lf 3408145)) (node (node (lf 3154370575) (lf 11275075624) (lf 3154370575) (lf 3154370575)) (node (lf 516147) (lf 107761266884616) (lf 516147) (lf 516147)) (lf 1663131) (lf 3211609)) (node (node (lf 12282159239) (lf 7822338321638029361206) (lf 12282159239) (lf 12282159239)) (node (lf 125907840344261) (lf 114359276273686) (lf 125907840344261) (lf 125907840344261)) (lf 7986798631) (lf 819747502097350696)) (node (node (lf 100616656707719) (lf 85221547114508) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044949476249731208) (lf 936857579513495608) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1908945) (lf 1335392)))) (node (node (node (node (lf 1138823) (lf 810727102059282448) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 1130531059751780372) (lf 57728185999369) (lf 57728185999369)) (lf 130305886871693) (lf 1103514964915290292)) (node (node (lf 9731907717) (lf 112160789856286) (lf 9731907717) (lf 9731907717)) (node (lf 64325255864341) (lf 138005219033144) (lf 64325255864341) (lf 64325255864341)) (lf 1098995421161226388) (lf 3195173)) (node (node (lf 79724190736521) (lf 918828890305691692) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 9395699724) (lf 1548349) (lf 1548349)) (lf 106994141370981130044981282) (lf 3211625)) (node (node (lf 156134677839884) (lf 918844281589432392) (lf 156134677839884) (lf 156134677839884)) (node (lf 127008023044231) (lf 882795691481956388) (lf 127008023044231) (lf 127008023044231)) (lf 15638257833) (lf 918841537910636588))) (node (node (node (lf 4630618117) (lf 900799098633388048) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 747687708499165220) (lf 15772000427) (lf 15772000427)) (lf 7449747527) (lf 2056435)) (node (node (lf 1140957195) (lf 783718700582027304) (lf 1140957195) (lf 1140957195)) (node (lf 1098981675319459988) (lf 1130534361642156102) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 135804116066455) (lf 3326265)) (node (node (lf 1220629) (lf 116559910174766) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 8781388847497343172622) (lf 4362592287) (lf 4362592287)) (lf 7315726437) (lf 3391869)) (node (node (lf 1351843) (lf 14227865684) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 91265371144230) (lf 57729259986953) (lf 57729259986953)) (lf 15906726059) (lf 100066497396790))) (node (node (node (lf 1006706695) (lf 6420241643651337650206) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 91269867700262) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53331750395977) (lf 3416479)) (node (node (lf 918813498284261508) (lf 900812292772921384) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107989974220062870) (lf 1130534363923857512) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1810643) (lf 3162439)) (node (node (lf 47832447049751) (lf 112162266251316) (lf 47832447049751) (lf 47832447049751)) (node (lf 680003) (lf 108861583835156) (lf 680003) (lf 680003)) (lf 16443547845) (lf 918841536031588368)) (node (node (lf 6641602578041397330052) (lf 1130517864806744072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035271) (lf 135253084520516) (lf 128107132035271) (lf 128107132035271)) (lf 16040943791) (lf 963882476215304227))) (node (node (node (lf 11208417415) (lf 7896026205547059920926) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 16846258284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8929188018558074372242) (lf 3277077)) (node (node (lf 96217938911371) (lf 810742495222071340) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564861) (lf 127552476479496) (lf 1564861) (lf 1564861)) (lf 1826911) (lf 3359067)) (node (node (lf 118208171532435) (lf 12214829110) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377247941) (lf 130851950936086) (lf 125908377247941) (lf 125908377247941)) (lf 15638257831) (lf 918826693899681832)) (node (node (lf 127005338427527) (lf 747682759824424974) (lf 127005338427527) (lf 127005338427527)) (node (lf 614411) (lf 936856480538820676) (lf 614411) (lf 614411)) (lf 16443662547) (lf 1597564)))) (node (node (node (node (lf 1204363) (lf 7527091316375616405520) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 1130538756333289492) (lf 128104447402121) (lf 128104447402121)) (lf 121510062301325) (lf 16577880247)) (node (node (lf 13490069641) (lf 117658348077086) (lf 13490069641) (lf 13490069641)) (node (lf 99517816152213) (lf 107762542116932) (lf 99517816152213) (lf 99517816152213)) (lf 48934106587159) (lf 3260711)) (node (node (lf 14026940559) (lf 11543511084) (lf 14026940559) (lf 14026940559)) (node (lf 8389140541) (lf 936825694213242892) (lf 8389140541) (lf 8389140541)) (lf 1876163) (lf 3178861)) (node (node (lf 10671546511) (lf 954873080487510088) (lf 10671546511) (lf 10671546511)) (node (lf 8486466154191170060422) (lf 9076689887159191650340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638241481) (lf 11543085091))) (node (node (node (lf 9463472261) (lf 112159850332176) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 891802896575283236) (lf 59926403964941) (lf 59926403964941)) (lf 5033746447) (lf 1711436586065756220)) (node (node (lf 42334217707533) (lf 7379508369780556333096) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508519) (lf 1130531063778312272) (lf 65424767508519) (lf 65424767508519)) (lf 1108003719927611542) (lf 3375425)) (node (node (lf 5704425477) (lf 7896026217641687826484) (lf 5704425477) (lf 5704425477)) (node (lf 12819292319) (lf 107761669537806) (lf 12819292319) (lf 12819292319)) (lf 7852630117) (lf 3506557)) (node (node (lf 1351717) (lf 1015904) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 13288128568) (lf 57730333745221) (lf 57730333745221)) (lf 68726792233005) (lf 109962102112320))) (node (node (node (lf 1543626759) (lf 7895981169550786134046) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 2056248) (lf 1433647) (lf 1433647)) (lf 114912724066449) (lf 3383707)) (node (node (lf 1171471) (lf 918826691282436136) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 76974940848136) (lf 35737953558569) (lf 35737953558569)) (lf 1827027) (lf 3457353)) (node (node (lf 10256777044238822162438) (lf 12080611380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1728707) (lf 7231862349700968775702) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 13087408144)) (node (node (lf 8412526040113556504708) (lf 1130534357481406472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 13959364688) (lf 114912455598217) (lf 114912455598217)) (lf 1958125) (lf 13691805772))) (node (node (node (lf 1122313) (lf 954849988058808350) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 16846323828) (lf 12282405043) (lf 12282405043)) (lf 64327403610181) (lf 3326231)) (node (node (lf 783713206245908618) (lf 810742497369554988) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2056381) (lf 7674728314962298044424) (lf 2056381) (lf 2056381)) (lf 778327) (lf 3318163)) (node (node (lf 7896026205551422750854) (lf 963882476215304256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412634141899923931268) (lf 91270471270436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959) (lf 963862690173468712)) (node (node (lf 8486322021408760414342) (lf 1130531059349127182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 1071964470836396100) (lf 1679437) (lf 1679437)) (lf 9224480056519836713138) (lf 86871082516496))))))
set_option maxRecDepth 524288 in
private def p21546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc38d85868d471c743514cb9857a0a5c34e8cb8998f1bfc3504c7986a2151423f836a89830d6c1ea8c78897f12fc26f84c098ef01ec63b4cc588d612f2661c5f50aae14ca660c48106d532f61a88065075212a465d8cbd02bd30be1ac8c2e997f0b0c65c471d8d7a1c742c44cbd8cf61b6a65dc56d09520e3a333ccb300ba1c6c04582d78dfe199a16ac2d506020b5a01cc1af007132e60d88cb8990f06c415f820d03ce321c2c74cb98ace018c0f3439986b60e62630c1b1025a0af40f3815f0d3f1a7c33dc7290cf50ade03a839c85670adc17c82b2928f01ec630490182da141425e48f79202251c19488f692030c7c18c831b120132de0db804903ad32d619b84fd0bf1092631a80bf165216fc124873d0d531cac3544cb38aca1632658c55b03bd122624484f0995f02ac06a4cad8bb617c2655c33d059d070e0d780350482070a654c1b9040316041004ca781fa08d4055825a8d671cbc3594ca584aa097411a80d6994702ac06b4ca1831e035a64fc0ab01f532760dd8235004d325615f81e69923006c2994c8f837215f42994c8b985a1982644c7330cc5321e61687148daf1b5c3988660952b2a541498a1c98f301141c04c578a6618dc2fd84f098a30cd41a2436986a20da25bcc7310dad2dde0d781c28c7b18d431e45f78c6e17da5bac3510a760eec1b445f78bee13c201cc2930a7a00e40e246b58a760efc2c6469d85c61a7439886b496e70fcc20540dd82da14140d340d981b2003c06e45f98bf2142a5b7c4f306da10aa5b6c33b01de0672378c3350de12ca619485bf0c81192618f84f90c8f14342fcc34909171c1c38486c68743142c24181928737013c1be42cb803e006428280fa8263002c3248646820316e41fe40af80f202ba004c0090002321a057c35b096e15fc1d040838a9a0dea040c53d0385001e1cd8059000e01745b640078736043402c8b6f00b6001c1cd805916cd001e003858303720d6c1cd805900b6017402b8055165231e45bb8c9107420f441358b6b18ca07f41cd805901062dc424e8c89169e015c5948055020a09ac07e80af003e003c08081a5034601fc1168b71093a289c512808105960c5415285e102a22dd423c840718ad020616984bd04fe11ac0a840078b060d6c1cd810500b2016c02e805700aa2ca463c8c9107420f445b9849d16e22dac09880fd001e007c1cd8059010602045b98c8f169e1584645800708f211fc5ae8b7905560542098c39b00b2015c59480810106098c1338561144e28940dc8c511916001c644840708fe2d745a78b7516f20134155855103ba077c0f4824f062a04c42fc4487890e122c278439b8736017402b8c9f168132361508632991700240008c8c975f13cc2174b558c2a18ca59fc27f05a10e6e0c0839b06b604340408083020a016c02b805517522d545d58c9d090232445d68c8b19122ebc24e8c948de30c7c1a4464f8c9e1bc4266439b821a015c1cd8c9f16852c961ad817307410e6e082805700aa327c4fd89f9164a0e6c59f4b2580ae327c2c1808306b601541d08b45093a06046448b24993f041420cc19f0355103e1ac81b700a2009a1cdc3d106b631fc1cd85190a4612d4258841909e2103c1fe800f06fd106620c8464993b0d6c5d28a491676292c1e8819f01f6320c63f839b001e146425a84b106fe0e0427984f0993732642c64675800a000433a4c998d2e1c5a64bc55b00a20dfa369c6ff0da532562bd83a08ceb050c33a84cc8d2f1ccc34b4c93833e03fa648c3d70e5b15d463f469b82620c52003c5610a76001c000872d0b1a02fc38e81c30cab195434d40b3831e02ca647c48119170024000853b0ac2322a646c53b19171634626836a9913120405e8c56990f1334629836a990b1ca437845f98bf20a2a641c0b101f532061ad839a98ff0d6c1ce4c7996da0d6c63c4c7d820a06aa63bc35b18ed31ee15085590bf2185a638c01f02fd1a36638868c8d27111432c86928cbf197c346463b8c6a18ea63ccb6d16ce31de2c1839c98eb16040ff4c7383720802373c6e718e31d0c3804c6f828e05340134c6d846609ca635c4f3092531a61ad83a098cf0d6c2c183a098cb06e42c1820098bb173462e472d8ac23142391c7430dcd19de39486768d071cb439146758d0619d2631c7330d9d31862c181fe8dd71d0c3754c5f8ba6111a62ec45d08591ba661f87028cb31964374465f8cbe1c042864c5b8da61bfc34c4c598b560fba62bc00900020d9c62ac4cd18a71b3c341c7330ddd195e38186570d06064a628c009000214ec1b48c4f8b1a313636787330e2d1cee357872f0e75312e119826e9893196c39f4c47816a16f46214c45837606f418a4c438466096231fc6350c7d0b2619982c898831b0461fc7390d0530f6618834498770d741af84f09873034c0e8825a986f04dc3008494986b09fc619c233065a0c52618c7370d810b2613d82c8985f155c1c04c2d8e621a7207fc0ff002e0402386c6bf06891b261a2865d8cba1b22322c6450e1a145a097c12f004d30ae23584948e6f1ce439b4c29866e0d240ce8c278d7e30963a1868c98470cb412a4c21866a307e18e8689869202ec36381950cb7196c3444c1d8176065460dc111069b1a0c39c866e869713ec28642e7869a0b9c1a54c19863a064a60bc4fd066e066a60ac3f90851304e2dd830f09e1) (ReplayFast.packedGroup 6 0x322e130808919160792695c58303f9079e03182bd03cd326601e83a9038a32646594d2984fe0cf41694d2789aa12f2692c51918fd348e1968c429a43059c09a4d1f8a9e076a68ec03d0a92345414986d50caa071268ac48106d5336625283ad071d33462bb854f18e707fc0fe81dd186a076a5cfc55b03b92d96181825896c7156c0ed4b4d8a7634521cec06f0739193e2fb84a506a7193c36d4131825a029c0198353026217da59cc04303ad2cde037872c966b01bc1ed80a4966701141f080a48867016c1078cf2885b10b426c8432966317342f84b2f8a76334439c4b2d84d615f4639472f84d61cba593cb63094a2d922fec62908ea17f409a4b238e2e318c2278b748b232d340368b9f0b22319c5984591973e2d342c883a301462ccc5978b370ad206145938065094a17dc36d867b00da061c5918b2d19aa0ae416081ff0b022ce2597cb3301460d4c03683a30afa07fc15c8187030a2c8c5938065094a335433d86db0bee14442b28cd9166a0f8459745f780ca17da68dc50b0c9a1c0a687c4a5030a2d725cfcd0f173d34662c081fc973f2e7c5c3423b847614ca2efc62b0bbe157268bc7170b0d2e7e5a6806d18cd2d865cf8b609a2b1b2c689cc4d0b0d2d365958d0f0b222e240c28b4d07b62e1a5a6c43916fe1cc403083a317162e1c1ea8b4d171934462008b749a1f10e45c44d0d990a1b6a5cdc56d09462e6a684c5370b0d2e6e36d8c85099d2d7e2bd8c688ddf018c3774b538d5a1a02367c6cf0d952d362c78715185a061c2b38b530dde2d7c65c8b4c96a72e6c2b38b5299ff052409a4cf58a72163239cc0370e7133862a2836a99972e2c2538b94974301142a6837e96cb12a45d04b6396c6128c5b24b97815a035a5a9cb9716a62e6c65c8b989987087c03680a499770a1409a47318e622e0a643c4f3183b124c273842a973f12942538b9e8b232cac5b98b8908722e1a2c7c5910a22163a609c48f185d2dce0378c808e5301bc3944a4187f602ca51fca3f148213c2429c45110a52ca63a1853b00761c5c631836a8e8714ec2c5473988062dd2398cb8d041a2dfa397c57d03f91cae33b800a873f160c1cf47298aea0e7a23bcc3b08ed1c4e2b38c868ccf0edc3334711864e3072387c06719c1092619482488e1318e4609470786b2342237fc3b319e91bf61ac8cc2835f0d4c65d4081835e020237dc63516511be62268b72838b06bc0e2436586a20d921b3c35106cd0b2616d82c8871f0d4c1c741e583620792320c6350c811b2e1df8cfe8d171b2c34546738d9619ca353c7090d4d1b9638487068d7b1c2437242318d7a08c2329c6bd0ca51ade35e86b68cd31af433446518dfe1942379c6ff0de51b7637f86dc8cfb1bfc33e466d8dfe19b2371c72b0dc51b7e39586de8d4b1cac35246718e5619c2357c72f0d5d193639c864c85eb1ce417a46e18e721b82356c7430d591ac63a186b084fb1ca413e46438e62190a28bc7130a2d1bde38885168d771c3c28b44d38df6134a356c6f709a51a9e37e84d28c9b1be426942f58d760bd213ec6ad04f908c6353823080171934005464b8c96002a321c64300151946328800a8ca7194c0054cb180ce332a2b7c3b50add0ade1ad82b68a8706dc65841c38a86070a06ec18b01b904061ae810096db140c5b64039842600e21cdc3590735020e1ac8082826b063409a45ff8c6e17fa0fec1b903f907ee0dc81fa87fb0d741fe41df836e077a0eec1b703b907660db81d883b706dc0ed41f9837207e21bec35906f90e0e1ac83828b7718e42dd439f86b60e7a145c1bd0515075e0db81d6834f062c0d34d0b865618fa1bfc35906fd0dee1ac837a8db301dc36c4ceb8afe33aa632c07b18c9325e1ac8c969a1310741bf4d0786120c0c1684c9382c6009a08dc11b192532e61df8cb884bb0a8c18a425784ae0bec12e4d058c4a18ca681c3d518fd33061df8cc09a0301bc63f4cff8076330267ec57b18fd10962a98424986b0cf461a46ef841a1bba67dc5b30a6532e601d86b5189a330263ac20d19711b660dc82cd18e904c609886d8997b0b0465e467f8cfe057a660c3510a76330267cc199035533c662083428bef0d4c67844778bee13c4099847689131234244436b86a20daa0f3c1b103cd1bbe0d885670ddd33de0838088840301dc0dc82cd040133d629c8cb299e700b40454cf1894a0e3a677c07518d133b603d8c6699a3313465944b389663342675c35b00f212dc1cf4c6180c63182674c4f309291cce24681888e431ccc3904ce7803e040a35cc7430d720bd22d1c5a30a65339609684810076050a670c4a506a6082c2b88ce1057a332a1cec35b0aea0f6c1ce49478372251a24dc62505a9125e24b84d709350236033808c8cff19fc35e86f499c7189425f438186b20e02670ccc7071d337e27384e109713376184826c99b70bec1364cd980761204096836b02be1b3433cc7310cf11bbe15e81e6884b0d640258424811b15b466381b101191b3e36784810e661bbc2684cd78b5a170266ac12d02bd331e66386dc99a7067c64f4425884e0dfa20ac425082a13c2668c4af09e1325639986cf18f115be02e856c83ff06e40ff408f8362016c046c56f192900060468001011d333e11d8314991332243674ccd806231e2665c1b10ae2079a664c0fd0352040a2b6c3530ada128c1c7471d8dba)) (q (ReplayFast.packedGroup 6 0x1c3c4fc8107139a01ac036806f144a09b45328a6d09761294493ca49144a0c14185818b14ba0b3c15e887701c2249a387c06900ea01cc03889cd14ca29245128a6d076a1c3c52e4a99897a2dca4f3ca9913ce0ea41df8aae95332a6455183b3153d279e4f38ab29593154c02283df18cd279e1d38ac8901305cc31282d28fa306340c78359008a009a2fac831018620222f2c02f0056279a2b1c05d071d070e2d98c8e806b070c4f485e514e229b452e8035139a00ac10b83cb19fa198c16b8c630d2e1c6c2b1835906b6298453285650d69158e3e88a610a7631e46a686b50ac629f4524855f0ac22a042a885f5037233ec53c47d1831a063c2078d151472009c29e81b90b1a159c52440358bca29c45368a5d13d2070c18782fd1b7637040db81b904a628e45248225006a14f410985670ee616343b487170e2a030c63187d106d229941ea8a609b8317945388a6d14ba070c6dd8dc1031a063c013835906b62984532853b030e06145038a25094a31526e0c045008601045308a39140e084c68e4dbb877e36ec1d183bf078a29845348dbf8aa6319a6ddc04514c1158e2b1858c9b7314ec29e8a6100a228e269fc1d104a53456028804f147200e45034c6788360dfa4cac05d0422022a454c20b01151f460dc8a4900ce15c40db8a39031a062c6168b790bee0e3c512849d02fe0ae452e820519611e5629185d08f1311044fc45e58bd2070a277c2bf1179070e2f28a7513d213bc5308045139a29b40e183a3076a0f2c3ca41c3808a27340288a3900521e2469f81c28f13084452e44ef93d229d42f2802909de137427583610a82101c2188789048228e4021804d139a281c53684930782345424086d5132a19a405d8cfd010e080c02e805b00b229945248a2518ce0e440b981fe8f2b1f44538478989ba13bc1b0843113d229d420385e505fa0c3c12c8795009a281c1b084dd09d61e24536479589ba13bc1b0843113d229d420385e500520bf418782590f2a273451c84070a82297410881c311521a6411686d306d20e8c1d587d18e5a29923caca390082281c3ca829314b91e5617e830b0f291e5e1d180008f2b0ab447d478989261204489476389fa0baa3abc57703f917963ab85e505fa0c3c12c84ef031a0c1426e818f031629d44f48a7914721e54120843106b2009c0dc826f14921e24130810313f1179617e830f04b213bc0c684dd031e062c53a89e90eae28e41208795085e10c41ac8027037214a43b18a490bca080c6dd81c314ca1a542b88067185a079412f810301de27e22f2c1b914921da410485e514e11e5651c8241031a063c3ca8405080e29a45308359004e06e42908a4906fe0f7c1ee89cd044e081c3b4475793d229d417e830f04b213bc0c684dd031e06dc2078dbf004e10c4530820306b6101c2a0803714ca1e5c05d87571b821f441b480a10daa27343348db89b830ea41d58a71044227326dfc18d031e076c0db851f004d36f619b83468f2b06340c787950f2e009a6ddcc7f07aa0f4c1134db980ba02223c4c18d031e1e2c3c4802686a7128c1a9856c9a93160c03d8d489b6f07ac0f68c689b6b030c0ca4db383d208aa6d8c14f031117262e185c90a651b0e282862502f612f2359c6b30d8536be31c85b909e136b60dd81b904d936ae22e837107dd36a623584929b4f08e41394da587de0f9c2ba8c689b47365c6d0c6e90a15367e22a84fb1b3b365c6cdc6e90a1919ce339870a8b2b16541c883e49b33139c27084bc85d70674125c68d0a15091e12582eb048d365e19380bb0329365627e88869b2701b413b4d91813a361213ac2fb05ee07ac6b8427184ea0c0c138440d87e610326c7c4690d5936360f482d49a0f341c1374245837e09120fdc58103f5362e23981349acf04dc6b341d98aaa07626c4c6351351361e2df863c853b182c14e4d858b4e08b26c1c1f3195536062e585c50a6535fe3008d0a98a30b846284d7d864a182c31f40c7819a031c0134d7b84fe0ac261ec4e1085d1a9e353873e986330f431f4345868a30c43204d79892a1af6273842e88131af42044d77829e125214ec325053a18fa348c6b30d2135d623781349ae7081c5d64d7181e609b26b7c32b1adb16f43204d6b838e0aba6b4c46b0975359e30082b09acb024c116473b8b9a034412c429d8e760a726b1c30904a9357e6af840a9ac315dc0fd440d881a357e37186869abb15fc68046bd8d7a1cfa6adc3fd09e135660a9861905a5355e0f4826c8daf016c1da857101161b5c1c74c55890200ec62a836a9aab153c6a9c04303b51ca61ed87289aa300f40e28c5b18f104be038812e965b01cc5964d4f833e339e0388ce702fd34fe34c82d719fb34fc0454cf38156046407e4cc180ea33f2644c02d19e632246604ce1890a3382397c0730e5d35362b386b49a2b00b41e08d149a971afc1a44d3d8ab634f26a4c55b00a231ca6a3c04d0ab20aac0ee4d4580960df26a1c4b518d135062ad805107050406056810099ef00ac02b8cf69a7f001c0004d3d80a20e0269dc00f07f9334e08c8cd289a714ec2694d398a9a0f743834c13809e304a383c04b0e0d134e1b5836908d2103437184d299a308746684d37893a31a20e2c295038934d603c872c9a6715241b44c8b8ad600ac0838c8a838b151c0e24d31829e0ac2697c3f90b7534b62b5805b0216) (q (ReplayFast.packedGroup 6 0x24ea52bc31f0fe61fbc309860f146e1cfc3a0865b0cba1bc41a4893b06620cdc19988a112ea062c13f8a4f0c7230d4529cd97123d293e2998a2903ea0b42526c30904b5292614f825a947304dc0c94a378c0218fa514c61f0c4614ca512c07f0229282e05181c70459281e19681d304660952501c5d70bb214ca2efc62f0bbd134e1e584d283cf15c40f349fd8ace34aa1a2c31f068922a602d88a8932b0ed44ca45498a9232624fcc3af165d1b3e1df86ce93ef0cb46b54433879610ca4f8c06519b109f60da827c846306cc11849ef864e36d24f6c32b03291096037842493d300f469949e7878233324e6c03b19c127062bd8d42933b0ca46c341af80ca06ba211c5550845249e1ad8dba906b01445b14823844235523f1c3e117410e7e03d839e8a8701442a147e1868e31046da47d1865630fc39b81931ace342a3ddc1e919551e2630f86230b911d0e27c850a8e5727c44f784f08e1f0b7c17346d7814e00cc39546d5867a355a369c6151aed1a660b5833f059d199e18482f9038e0952331c32d038e358c6b5465586060bdc2f2c5cd04b113ae19584e5817a0652211c04904a2077a209c413084613c226ec0310a76199a269c53b1a263332212c3d91b8510861f08b3684c300f42a4836a83cf17dc66381e6844f0b5c38d858e82632b845a3820f167501560c6818f00a9040e0388102805300a44e689ed14ba29d411383a304c200d46508421084e04c2130c095044f29d427284eb044e00d4387806f00d612ec1308a7114ca28945368425094a20d2212c9e7159229a41d783c5155d0986113803514ea17740378260844f29741138a748843063c12880d4826328e4530803d02610da601e854916ed09865328a7900d21e22113c18f01aa173406b41e5803a3242098c13114ea063c06b80d507fe08f41288a390a920da462d8b76805329d42f480288103046464f402994ea079401483a3084a0982014c02914e101560db8049004d00a60f28029001a012c023813114c2281c02a89f900ae322453640558232062c64f402989a600a41ad81e5026229d46dd80810842089c02a8655011101560c6818f00aa016c01381b7146d089e0f284d301021084014835b1b7601fc09881bf044e198c04480570bc9108653a818f020a035426e8c5b084117962f280888cc729d432ac66318c610822f2c18d031e015402d802713ee04643a4408180520d6c6dd84d303ca04c40c780db194208f408285e501021a6416b808900b6015c08c89f68bcb29d40c780db04a228e2269c1e509a629d2014c1e5026229d40c78a6500ba159401484d30112198c16b8c630d2e1c6c26e842101b636e42c5442187fe10842138a6916ea298226ec13114ea08f412880811471134e0c784dc8053017453a818f020a134c014803101ae109c53044d3820a04c453a818f09a6035c6e480d507fe109c534823d04a229845ba8a390daa195404044d3820a15944e080b50262012c0248db914c228e42f280d9047a020434a869916f21b4c1c7836907e613fc22784d28bcb012c5308565026229d42108a6916461d0a26ec029006200bc5308a39084e094406d41e5806a13740398a4909ba07942f2803500e204c45328a250dae29b226ec1e509ba29922f2c02b13d113764fc87bb14e9079626e803500f61f4403a800d026229d42f085e503ca29222f2c3d11b7d079653c85e5006a015438781e50d420b5c044826199f629c20f2c56b03ca09844fc47d1806a01d403d8055026229d426e85e10f7a29e45308a4913f229c44f483c319151ef61e8841a89bb00d403a807b00f2006c0988a75149227e453889e9144a29a42b3802b079234b467b8a790cc6198416b85b30af6318c616871b0e7232fc5308a810dfa33d453e441b8836325a098ca75040617a40988ab309ba0c2c01a807b0bd204c4559820309ba0c2c01a807314ca27e43ddc441087229e42f08a6889bb29c410a8a38826304c44e6430b8092155412881da826306140c387d114ba080c27284eb0262208c1f083db09760c2c5328a2509d613742498a6d031e063403681b9004e12943f18a0709022982185c4e509d612ec182830b059e28943f082bd14da29942528095031a063c3dd87bd004d1f8627584dd092606340c78a0314ae294c3f08a4e9047080c52e813113da330c052806900de292451284e509d612ec1858305059e0c3c15e826d14da29944fc84a5124e208a098c99d0262330c0368121006904c6526813113db04840488034933b2a3c5058a29031a139426e84eb031e0f841ed8493150a12ec54487e1890212943f187e1012a009a098ca2900c606c45478a0b09ca13ac052806900de27f425d8a89094a15c44ce8ac9084a2a344f683ad026126765478a0b09ba13ac2498a8509020e9c4ce47d18fa22976006803f00691f4653882030fa229241068a5c8fa306340c781b900da1f44013803506b604846e48dcb87ca02926e4c4211941371e1c283ea9b8b0c3c17e818f01ae036402482549b87048c6e0c03f014936ee0c6818f037201ec0134d4d80ea0fb2043c3a3010d34ae29b820f0b1534560398102989b161c626873899fb0cac3204cfb87860f2c54f4c7980f634aa633c18b03552ace524820f14e12a8e34587410c811c36612870c8e571cac0a146d7894a1b5a387c035061e139418284eb13d2) (ReplayFast.packedGroup 6 0x389e1af83590921380e024804705592cf658b8e03167916a62d4822c809b0ac402682ae9c47061c7114e2589e610c427384989c47386402182ac9c430ccc1a14e1f906a10b270ec46b1c370db46354691837606e413742c58d220b1270cc2ad1c22076a70bc27f0c26183c5274ccf8c72333a70ac26319552dd623584f306da12420bcc4490be105d60bc8175004d01de570807704d92c6631b8b7495c309cc136857d03fd04260848ae1020e042c58c4e1388e613c26f3c31b06911f6e19f8de68fb31f643ed80269c230ab42ac82b08f370abc2aa879a848f02fc2df82469c1f01fc0894cfb829633ea706c5a90455382e282817b034d35de6bb8d969c13084c5d64e0789d2136c2494e01889e0394088434d869a04526b9ce01171a35cc57b4e019c02083c10a8b7e9b0705bc6c14e0586120a8412a4e03820e2bb2700cae304122b9a6ffc3831a82012c1294ded865a07446f64dfd817a06426fdc2ad1bf337e434587411afd37e609b8df18656064a663c4710c3a183c6634279865609e25a1c27f059d2c4605a8df086630cac19840a981522642570cae1162204345a14df7939e2b7e52f821714e504265708adf02122bca6faca5f1496082c4e74df382a637ca14fc29f062937ce09b81889be3196c4f64def8ce2044a6f6c03f04a537ae139826d0afa01b40ff4b1b96362bd40838b44995301b46544de9890618fa503c5cb140d379e312817b05a5379620286409bc707ec63281f900ee12fa6edc27f0d4a30d431b8dda9af313cc6bc4de189e630aa6efc6c10de1377618f863e94d30c745344a25944a06226edc27f186a0cf431c8a4e9bb318540a782b29baf1ae43408d969473353451c4dd5838e095a6e9c5a507d902a605489be839f184c0e782b29ba3173412b4dcd863a0cd46b6cd4d09c933ee0e682b2997f33ec35f4c9383d21a623f0c31d0fc130f618e84e494a70d040d5473d82e20e4c25f466f8e7a2672178cd3d0433135c27384308153086408282f1015209fc0f48699035502a6054831f12ea294c1998d4c85e30a3417880a9134e23bc529891f010a1a1c05d867108a60452333c7371ad90cc63208c4913d909e639b8c3f13da190405a85bd1a45097e26a8c3c81530a341788219134e0cb412f80a906620cdc19988a112ea062c0b5827f0d3207a461a87d111de138c229866f010a32fc0d34219843224ec13c86f0843324ec3338218925318e411b83148d4b0cb40e98613055d199e19a832d04fe373210cc92904320c7c1a482798d8230fc52942458ba617c2118c5a50c6505a60b48c9281530c7c054421992520c7c10c80a986920cb411e86c104f230fc39b89ed09ca342c32080a90a7e08c210cc31f0de21b0461f8a390de21b1435286c10e6e0c7c12286671afe0acc0df82189b9f01a4052421992ea269c47782df03c6021410c4667865a071c3334dcd863e34ae69583489b9335340c94dc383a6184c1594d2b8fa21b020b1c1631ae9199e15682b30cce18046954dbf868636ee613819a9acb071c6dd8d65195136ee2d381c704491c9e05a8bae846316c411887270b8109e636086bf0c6a1f4413c86b89b730cec0ce4c33831a0a046194db5865635dc0c94cd981f233626c3c1d102960aca6bbcc491a1535ae61f832d14e1359e22e8b309ac707446514d57865a172c0e9825a9aab01dc0fe4d4d98820d22542c5a91509352e6128d4a9a670db42164d2d906a125a695c5bd0c7933ee6128b6c94e329c418487d094e329c412c4cf786de2aba67ac30905f60c3c11d4ce186120bec1574cd981ee009a666c145004d331e14185fe8f370abc158804d03b51e663cc879b0a6532fe06f8112995f190452eca5d0e8132861408026946f13cc1b68a3709212a8e1948aa31b2d326619485bf0c821cfc32d8db499232abc006804518d20fb2645c26f174209ca644c04b07dd08ee622823b0629316e0248cae92530cd44944ba180e607fa5bbcc4105cd24a6199892896eb0a0c18a4a4d86b20d6c1f242b5949a0ad25b1c315188a08dc2994b3b83a6095a59bcca71a9a01a46534b2f80960e0a591c5fb0a652ace2a98aaf87de0f940378c68951f01b40fc4a8d86da10a2544c1d104ad2a160f480a304552a0611b8d2e94fb342c53cc13714eb180424b4a71816a27b2536c337033929a61a386c1187e1392178c24512b9092618f86fb04921d041788a5d8cba0d22505c5a91415295e0ab8501033528de273842893ef04dc24b47ef86da1a260a78496848b26fc4c8831f0b4a1a242de8a570c821cf439f87410d52196c32e87ef11de1bc41a4893b05e20ccc4ba827f03d227dc1128245123d1fbe2d287f30fde1c3c4ba86330f1213944d8468993220c7c51b8a690cc6247c52e897506661a22534c99111de28dc2d286330c3229744ba83330e1e0b7c35f86c10d6230fc52987f30fde0cb43e8827906020c2414182c703c2078c49d8a07140609ba52eca370b4a18cc18f87f30fde09fc30f8a5d123e02ec6cb8c210d0e30fc345893b0d521b043a083490df60bc44d88243037e0abc2ae82fb1452280c6974a5d84fe0c7c19687d1055e1b040e9834914ba0cdc0c588a0946f0c7c51b87410cba0d241988337066622844ba862b14cb09fc0b582d28abb0dbc2ae4a6186da125a52ec32d0fe61fbc13f8a290fa218e43608c350de2)))) (q (q (ReplayFast.packedGroup 6 0x6bc5338a551dee15bc10e8203036e08842ac8a73192b00c453f858f14de325438b4a5594c606bc2b781b714a9353e0d78a66957700c46884a558ab6299c110c6390c6e0d6c75341af8442273c2b7821d14e6080c1db858f0ade2954771858103e207b431c86370ab60d6464783b70aca1c545bc8563093a2a0c53d81af0882289c6a789fa94ab3bcc53142cd8c6e160416686288dbb275c2cbc3c513b114e629b853915b62b143de8ab88adf08841158597036e153c71c8ef714be088431c86371dc614cc2b78a9b00622a64101862f14aa2aec04786a105ae22a22b7c56f075616ac3e9456f8ade18bc555456f94a2080c04786a10dba15bc5504ef78442273a71cc6390c6e0d6c71c4ef58aea08aa779c20309b93bc61e58a589ddf0ecc4ec4eeb87822b2a773c3cb15613b7e56583b713b12a6654c89d915620eac5504a999532274c1da8a9a95330e9c1e089d484433b9c1d18eeb044235747778a66945f2a441d98a8a844306147758ee7043608841018a991dbe0e8c7768eef156234f45458a55145e2aec2538c611422123c3194a99830a3b9c1d184e309d22a62777c3b314dd3bb677683a907662a82776cab1077e2a6a775c22114e53b9e1108ee714e53ba60c28a329dcf3b9c10d8ee88bb715ec2ed4ee9949630b452f86ef030a289a773c22104061c542c78a729dcb15ec53d4ee38c7218dc0db83590ab614ca770c53f08fe10041b24edf8aca159c52a4edd8a7614e45544edb80da010c10d80a49db30cdc27e864681c7038c22a8e789daf1b043638c3f0e6e1b94658c3a11a151a7634e8cb08edb1dbc3b882db0ed93b5621784e70da53b4e26187429da330fc6f84ecf95de0e9c5784ecd97122c2c1088bf09d97139c26c84909d93061c24b4dc19d523702763c4f309213b1603681fc9d8709fc6984ec18aea0e6275fc59907c92f56191819293832f541e183b7179d265632e82e6921300bc4ca430f863a24220b1c14702c50bf603c89c080530c3c01485bd05fa0962758c31d1d6105860c681609d7b0cd4199892a9d1f3a3c73f8b0196020eec5874ebb855e3ae660982ac9d6f0ca431f4eb5864e0652696c17319c526d60a786151a5a3762484c3271211267e4da89a30986267a4dac4c7099226d2759c017001a036a758ccf1032934860a28d209d5f2bbc5d2820b17793ab627e84f9113d3aae2ab83829b7313f43ff40e181c236e2754c017001a0352346c68d0a193a9e2c18532965f109c5974ea5842a081c5dd4bd597aa0eac5ee4ea397c62bd410b8bc29d433a8446984c311a93a8626484c711c53a7e46c84c911cd012e025837c9d3b2bdc57783a915e13a6e27384d909293a6619381929d2f25f426489869d2b0c0417b82ae9ac70cb412a8d6304b12426195890899ff11bc67f4e9387862fda702c32d03a2361c70282ac9d230c740ca4e8f9d1e2fec1d58c049d1f0edc1e18bf49d1b2f0c57a8211171539d669e842c9a4311cc69048018cb627ba027c04f1cea20021cdcc9706f60e6c2ab82b29d172bcc1058ba8984f309c6f34e89930a02f4417404b80a2012a702c32d1c093a1e18e8dbc9d0306dc74040cf819e009a67fc28119fd3a162aa8d529a430a0469047958a321e52741c33706912d8e1968b62999b011c6664e818372088a73fcc0118120edc5854e7d8aa60dea597c553165d01060208ccc994301bc02180a48d1b1a340cd424b89fa092c0cd42b5833e0622027c45b08ae200a025c32d0096013c15a4bad99422e8c5d6821715cd32866508af7041a2bb2650c20f04162f125a1c281028a04d2039c07100e62d0a622cc4519420c5273dc07100d2062252ec31f14ba377273cc4fd066e39de286868d03391c36386819c90c30cd43788de710c139d622c88d085d713f419b82ea901b0c6c18f880c9ce713e42554e6d813a166c7364019803200340a84e298c1a38a2738c9ef1cdf31046f34cb7866e22820ecc83503b232dc2164e4d865630fc39b89ed0c8202d4726416f82de07cc16a4e6985c239a2736c1f1045539ae18c8c289283250446488c705b6233271bc00f1c6d2c8e61d8b2309e139a60e08b829ccf073404c82229ccb07044664e6382ca0a3a730c6151a61397e1048b0c8e1336bc3844e5d863e190272dcaf515ee0ecc5784e598c3a18846c04c578afe315a359c33912e90b1e13d83331c421acc1634e57894a2efa72ac2db0e1938ae71581929ca7072c1124e518b4e08aa727c0b107f939362de82569c971abc3604e49850e0b42144c1e9067a312a0b0c63705120c520aec31d069100160b0800502b935b618e8d6c9857064c68581371855391e61f8c469893311c6248d7c9c8b072404c822c8d930bcc3644e43836e06e41124e418392034c12b4e3f850a0b4a662c505198938f619989749c7708fc35c4e398aea14ca71bc00d01f9382e19f8e0a8f771eec36a4c2b8c0230aa3ddc3090f75259e16d897485e70cac4b3428f850a1eea121c2f3051e090a71ac1f304d938ce2a781dc9c63061c1f74e2f8c4a05cc24d8c79097d34ce22e8d329c5b010c0c44ba18aee2e82715c2991a15311e191814103250a760a0829c8d5f0cac61f87370d5d295e19c8a568d5f27b462386408d0b01445cf429b8d0a1abc14d4967987e1cdc0c982971a152506715894105c2259a715c2dd05be2512714c6110a65) (ReplayFast.packedGroup 6 0x12642f38aa68933134c5358499007615142a085e713bd12662698a6b093200ec2a2c5e7156d12661ad84d314d6018431c8637036e12642af85330ab2161403f8df7192912662c2807f1bee126429b8061189e0d6c31c8637036e29ec537857b13ce14cc2ac8a7e89a729ac24c85370b0a01842b0854f0b1a298c4e78a5f1bee00c4327858b18c61c6c16b8a6f09a61b2c4548a7f035e06dc2ac8d470a89193e2b0853700c2345a2f2c9fd1495163601d8a668a9f00ec5338541835e15022a2c221140915061ec8127194112662f68a768077150422085e314e6110424c803b036310e44fd403b835e1cbc4f58a4b009200ec0d88385035e083c4e78069022e372a24cca6300c229cc2b2853b1899110621b8a7a811f100c4f5403b94c606c40eb8061035e18e431b81b7088200ec2a7808f0802193c468408f8076153c0478137036201840d781b70932381c31b86170c5a0a3455e8ac709020d4a24cc1370c7218dc26d84e909322b142f284850efa15122a0c1b114d500ee2208541011e00ec0d8806114e615942c58b290e2e12046318d111579110604781b100c2110456185e9157e1594594848115791106047813703620e1403081af0c7218dc0db8e070b1a156434e86b50902234c3be84408d6b18e431b8acb0b2616943ba85328d3b06bc27684e309b613a42b28cb913f219ee566830b0e55163604781371c0e06c41c28061035e16342c283e511a612042428ad08b1b023c09b8e070362075c03081af0b1a19d424288d30efa29dc0d786390c6e06dc18585550a8a27ca2c6c1af0806236c2428adb0b1a177456c458995aa18b45f4408f835e136c274808f1a8e12442c44675835e2b6c18589f48c9f1de42a245e591a611fc55e45898b12023c0d881af1a8e2b141c28061157a11fc46985998b4a0f922c4c5890802100c0d7859793d60c2c53b458d886e2b722c4c1af0362075c3bc806111a20e1431c8637036e0f942a785458b3214ca288c1af0802100c212ca1906162792047ca1503620e1403081af05fe0c340db8e07084a15642a78e11143a0f940474425870a18e431b84e309d2109425c8a1f09461e0446a84419d7e14ca212ca130c7218dc21b8a1b0af214cc3ba81e78b4a29320d8c1af14de06c421285650882351c0f38cb90a2218ac50f4511870a138c2748619094612e447541e78882156431b8a6f035e351c212856503620e14030863909c613a40db8a0f150e144425d8a2d00ca12942fb81e70f021b6c52885330cf6160466a82c1155514460d780610bde06c40c283850a8911062128565036229bc2f7838500c206bc76e85111552163438a8b790bee28b42208483141e060c2a2c3eb11b1110655484e909b6124403081af05fe0c3446983eb0306283c2208a868a2310940d88a6f09ba1594030851108fe12044f08a1d03061ad451a871516f217da288c4e909b612440d881af11cd10960d88a6f0bde0e1403081af09c6136c2748aa5084a124456c847f11a60fac2888183097628cc25288e28a232a4c56c82ff061a285c220c2b1052e230a212c5ef154a06c4537838500c206bc6a38e07142e1204469842507d506c62f78df7035e06c46a38a63141206bc03085ef14de06c46a384250aca2d32212caa5142e12040c28a33094a193c2888c5486a7128c33a8352836329bc2f7806103622a9456c8ee90a8a129462a8187142d06c653f81b1084a29bc0308565088214e61068a5e8883294423f864e884b06c40c28a23041a28aa004c4a300120d4a0d8cedd036217bc31941b18aca29bc03081af0db206c42fb8a2683631594030871c811f235c469860b117d01ae105808e80c30e8c030806b0362325c54c41d7835e13b426d842b061610a20d8c1d7084a110469c81b08883075c0d78425061613b426d85ef085110960d784ed09b6109441a842b0bd610c2212c31105fe17920ebc1d700d601844ed8ab5076a3b7a0ebc06b00c2075c1db8ee683af3bbc4ea406b80c206bc021806b1c661a140eb8eed1569075e03081af00d61a140218e33084a0ea40eb44259dda2a920d8c1b114d60eb453741b180c2299a035c06114ce06c4146806b00da10941d9844114b228c415e820d0d3911060308a2e884b06c4034842514e615cc53d844113f510960d8801d0c7218dc0db8ee30a66153c55281d7874e2b2a0d8c1af00860e8c0528127074606bc02180a500c20c4417f811d106a1cec64b411d823a06c455883a5157906c61dc83a71559047654d8a9d075a2a82030c3a300c206c40d7804300de32841ad831109da06dc29c8425023a02cc01381d71a422dca0ebc1af06220bfc0eb81dd0aaa096229cc35114d60f14537406180c20d4610e8a7280c301841d183c907960d4429c820f0b1231dc5284589836e156c2b7c221149514e65508ee30af62b3c771855f0b12325c1ff81af106a08f438b872119ae29ac3de8acc86a301841c283a3154206bc3428d3d0c2a14e20d8c06113a6156c0d783a3106a08744ed831105fe165c4eb87bd02471c1c12c406180c20efc5374061843a0e8c77589db00de34940d7821d1dd6276c1d1806f008632841ad81b70442077452d8061157e0ee4565406183620a341a8831109da047409189ff13e602cc0308027008204ac50b86d709022b2a10ec1b70a9e38e20d7c56f035e0e8c63b8d4e835f)) (q (ReplayFast.packedGroup 6 0xc7476c4359889a14321a8c0e50e210d3e19f8a6486631c0c39b8d7c844f0b84173420f82a6305a0f3c6150d11075e0eb8bda835f2f4c1d58bda81db0e9c1d98b02804b13f419c868c802b0d641ad8015004a03b40f381af07722f3a0d7c35b17b103b60f38359075a0e9c5e84025804a079c07683a506b62f6a076c01517bd00961ac8bd280470ee41d38b04802b1fcc00a8023044e1faa011c02303ce0e8c2324023802a11241958359035213ec28687010e061c2c6128c3f0e6e19746f88d0b00460a5c0128dbd06a21f0a012c3590049008e61f89ed1be20cac31a8359004600961a8876480470d3c012819d01da008a012c3370f9d008e0cd812d0dae00760d981b505e9005622481e7002a13242878703187e37c439b8d0b08fa181c09d89ed006633f438286df0e02083c6248635069e13ec35683f307ea0fdc00e8023004a1d3c3a38da30b821c7c321800707120f32012c73719fa16f461f89ed016a348c3d08d970ebd008e09381e706b60d642f78178803b11240f380150992143c3818c3f1be21cdc685847d0e0218d427d86ad07e6312400e87a90f461184224850f0e061cdc67e85bd0e96368c6b5878a803b11240f380150992143c385865d0de21f3a00ac20f1892112429585270a3e009400e80150a5e0d6401183650f620494093803508c21f641f9830b0b7a16fc3cc8dd504ae1e1401d81af1d5d0c2e2048cfc841f3124224832b0616083c36087030a1e0d940d487671d061f1a0f3c7d303ce0cc43f28c4906ba0d921afc47b0d590cc619881e706be1d6c3e9835b004a007400a8359004613cc3ec84eb0b4a1a2c1f587411a161804764435f8fa60d761ae835b06b2049c2cc435d86b60d6423183e686630d641af8330844f0d641af8c6b1bf20d720f3c36b0696079c3ef87d306b21c0c61f873713da33f405a85bd08ba10b20f3c1e7044e1c0c61f873713da101c67e422786d60d2a0f3c1e706d61f4c1958025003a00541ac8023081e089c1a887030696118c3ec875b07e6139405e8d5e844f103c11381e706d61f4c19587e50faa13ec286870308c630fc2728758881f079c22e87d286bb13cc713422783ce1f4c22e847906ba0dac1ac84f5044e13ec2868703187e1cdc6f88d0b09062a8454f8c3a86bb079c1b5863509aa13dc113850d0e021c0c61f87371be2342c1ae847d09061ab41ad835917ea10f42f38bfe86bb0d741ac84f706d61354113850d0e061cdc67e85bd187e27b405a84310fa60d440f387d5017a118c3ac422783ce1f4c1ac835f08c60d9462487e5044e389a0f3c1e70fa50dae1b587d2877713ec285436b8892079a1b2c75b01521ec21a9c32b187e1cdc6f289ec86a330fc39b8a7d1be10cc61138490861730fc39b8df1090a342a113cdf9092508862de821d816a0cc2107c47f090236d20f2c03f1911075e5f284a916e106c639c83bb1a2506be0dc853303ca0054639417993823a72091cbe104262f0201ec03d06d5023e2bf86fc80c3014401d89271a9100ee0308a6b024606bc01d8685011e18540bc41238076156c0d7883506220bfc20d8122811f00ec0478d3d02f311746a041178bee28aa047c1af00761a1417f830d1a61018603081af00761a1427484db0da5023629c8a4a81130f545b940618076156c030863906b218dc6478a7b0076156c04484c1011d01a65338a83094629ba030c03b0ab60224260817914de00ec2ad808909823b8c2bc806900c2299c52f8a4b011a2a0a034c089007601a41f08a7280d30d44034803b035e1a1441a8061192e34f4533814f08f20a3417f830d056217342c48a1906a62b32044c9cf011200ec77181170b06299a08bc089022e0d4453341178112299c01d855b06b2018431c84ed0626138c26d81b718ae297c525805b0e262a0a044c03b1dc602245398573088102264e7858500d206bc030805d15be089c08b80890056165a08bc069035e04342cb406983ae273c0d7803b106a16f418882ff04b2045c53381af007620d42de831105fe09640d881af00761a140288359061a13a40db8068822f06bc01d883507aa32840688c9680d301a408b80ab193e103c0b48ccd02690236106808c83af16f4224803b1dc6075c10e857b0be1075e01d8ee303ae06bc03f844900c20fb456f88d883af15cc0bcca7b011f10dc533403b8b1a023c10e803b00fe126422483ef18ed023e5318499011e018401d858d043a29cc55d8c630e2e1792047ca7702f212640d7830b011e298a0bcc03b00fe163410e849908920fbc24c844903ae01840d788d10b1a087401d81b714e629dc10785550add00ee01d8179043a299a0bcc58d02f229cc4e7822114ee0d6c31c8637036e155477285328443298c2b0849900c206bc29d85870e2e318c39c83650d96088433a8d4708490d960d784ed09c6136c274867a844301842b084990a76161c38b8c63139a11fc1b281870a2105e61ad849900c218e431b81b702f215041108aa515ae15ec299855915b22b2c77086d10cee06140c38a33142e2a4c14b8ce48443298c269806f036e08842ac81af128e160c6828c6889a712641ad80610c7218dc0db8a7b0af614cc2ac8a4b0ace29fc53784d31dc1150624c844903ae01840d789d3080237dc1f788d089a7318c26941798932174c2de817889a71c5c68444998b1a08745398a6b09a6) (q (ReplayFast.packedGroup 6 0xa7229ac5ab0c6514ce2d38e428a5f2c9c5b08b9c85bb0b7417087b6893705cc24d43f781320724111418f831a063c01383f71b59070e13981c304d903b62938ae080472704747802301da2bf2295c2730d220f0a293c017001a035a291c1e7192e376228fc6350c99144619a8e7081c30cdc6a580e0888f13fc2298387088d11165ac8b4f094a2d5a087c3f3089e19c43718659021e102c222807f06c2371a284c673022505de2398177097913de27e80e089df0c7c65744ed987e1cdc61544e9826e3b4226ecc25182d136e61f87371be230dc31f44d585820af45d942bf96f60afc5b344d38136025401340158156011c00a44c18a4609fc2928519045112e65bb8d96894701d46404491885a150c5c443fd863e3a0a186cdf10dae27b217fc46909f212b2156c30d05fe00ec1568616825f16d405683fc802b00540974485802a2d8a23dc0151889010600a8040887b00547144175802a05d20b4c01502d110ee00a8e588863005470b43c3802a336211dc01504750da600a8cf4860f00546ed42cd802a1e220e1c0150385096e00a8d808453005452741fd802a280a0e2c0151451047600a8c6e822f00542e440c7802a031a046c015193901be00a8532804f0054013406980d22d2c21c8c0680d310dc21d8b48807f01bc68140398a7a326c01c402f805e00fc52f803b042628ea01ecd1905a607e2017c02f18ee0054537803d00d200bc0dc803f007618e4276863709c6136c274808d147e159408b811d038a160429986fd0a6a1354659871516f217dc2b18a21030627220e2c4e909da00ec27184db147e045c25c89a4823b00bc537808d09d213b401d84e309b628fc08b803f007a01a42c282ff061a047430c84b9129e3ae4319411d805e023401d803d00d206e431c82ff061a291c2c086fd055e254208bc03b093a128c2528a47059a2882046c03d00d200ec17f830d011a304c1568951002a00bc03486370c7206e401e808d0aae14cc60984e909c6160425c8a6f022e047425189a4823b2a2c1498a10822f11ec54b408d807e14f45378069011a121426a856519661c5438d8b7905ae17dc08b81811455045e14a8909146a060c4f0408d80760c3417f82af00d2254201eca6f00d200fc04684310a7a00f45438a9b0426159465987170e2a1c6c34b8b7905ae00e42fb8909141e28b40c189d2807b14f401e8a8b0aca045c10a89d10b0e159438b871518c62de436585f7141a060c51541178aca14f426e8cb31972274438a8a0d03062de408b403d8426354408e803d09ba299a01ec53d0c6e138c27489d513c21524659828d0e2e318c34b803d13d20da423c86170aa218ac4ee84b913c616fc25189a2823b084c68e81871411023663b802e80d300fc0178a6f076610f2017c03f0b0a00ec18882ff061a0234260822909a607f4034811d005e0c1c4e489d913c20efc4e98557182617b438382ad138a27744e1825b03890c1e01d831109da0bfc27184db061a13a41e583c314862b445508557182617b438382ad142a2b3412d872b038b0a4c12088a4823b2a441e589d080d33bc44e5402f80760c3417f8601055e1614114808d060e00bc4e489d9052a0ecc08e89d519d60b3c4e382bd117900be01d830d05fe1804157808d07960edc5218ab1005e12440e280690d2a33ac61686ef1461134e01f808d0b0a00ec260822911b113060c2803b007e1614112808d11b200fc183830d059e00ec2c28225011a0bfc0c382ad14be29bc5258a09144e2504263856718c11246548829515a1121655c8295151501a6186830705a22a4452c806915a504764f1803b13922744183830d13960b44034c20509dd00fe539803f098218c426d84e900d215342488a6f14fe04744e78a6308fe0f044a640698c6e18e4242862f09820c1c186806903720b440dc8a5f1bea1db2034c0150c6e18e4242862f098218c427184e91c7214cc25c8577023a01a46fa88c4890b00547408484898300ec17f830d095318c4157411d8076297c51d829514fd00fe5398185030e047401f8121198618bc254863109a912a627484e3097a00ec18682ff055a297c5378307061a0b3c5138a830582129c49f411d80760c3417f82ad062213b426d84e904a617a425484c109a61f8c249811d0a96135447c88fd06c62a845548483141d135601d84d4823b13a426d849300760c3417f82ad0c6e185c2f7811d09ab135451e8a45052e280208ec8f90f1a38e408e44d5952a0a5414c8a0c89a7136c27484ed06220bfc01d8253061a0ab425484c10fc6245c47d84931892244a260c5ef085d12a601d8a3b13d6090453b44999352254462489a0890b166c2d1447b8076291c1498a1e888301741da8b9a887b31dc5334431807628ea0fec6dd07920f2c55e406d80da14640fe434b88aa0d2a039c015067a08cc13f8c351866063c0148e03004e01cc71a440586120bec15640cf80a220d46918b9e80ab005406480ce806b005402a8034880310c42028b1f08022c72202c405080e2fda218cc0b1642100c5fe4425863a17e220dc31d08aa191a207c6251b1906c629d81b088131cc420482051c1110265d1820917890ea65f98beb07522fba0eec1dd04a90fde08c803487570cdc6f343a589f614221c4c0df016a04a200ac0150fed0dae01d831105fe09521b2c31f0bf10d7613f8e1886b7) (ReplayFast.packedGroup 6 0x391c381454f822e09ca1fec6c107f9151e19b8c2716d912a64f783718dd20d621abc3711b490d563f8835706aa13ec25487f50c6a1ab438083590a8e1f72254c7f109f61fa43fa87f106ae0d5431a84a90d5a346c39a84831a15152e34087010e6a27b46f2850c8a8f0cac31a87f106ae0d5435684a90d021c0439a813713da14346858641016a112430085bd1af114ce0e38d908a630274094452d8e060d6221dc153087514a630082308a43169439644e98c4218740104175847205d2254c35706aa12a2269c3330ce90a561b6829489830db422f8ecb085512a65a98df08927031c00d8379092511fe2bf82b6855f09fc3ed421d86da0abc3008a371d9616f410e8b6e887b0c7c6de443b826e0f0e04f818886d30fec06343078a0a35a216ec57f007d072e0e585a10459069e0dd81a685a3113441e42cd936e26fc624895c857f1ba432742af89e636d468581370e7e2c4460e42958b4a11741f7428f840a2ea2103c28f15f6081c5cc428f840a082c5724261970208445db425b8aa216d4010400980120a3a12ac0090d6900560048014848b0024269422980121302039c00900e501560048054811f0024047422180122c8a020c009008107f6004843c82eb00240ba4169801205a20e2c009087506f60048368837700241e141b980120c1a0dbc009059906b6004825a823b00241144117801207f207ac0090389031e004811c80df002408b40278012031a010c00900dd006e0048026802716f41224009844206b40048021062e0bdc0dc80f5036e10240dd85e304de18c43038a390565002600481ad05ee06e407a81b7081214a40dd81bd0a962e8c04f85ef0bc62f04137862f17860b4400983b9075a2ef401f8bbe802703d43d381e30f7100260dc80f5036e102410180130036002431880210a962e0c5d18bcb166a2ccc0528533177a0e8c5e1806708fe09843668b790ada18bc5e64021835a0bdc0dc80f5036e10240de856305b9002600481ad044203d40dc8013037a06dc010832d01aa185c0d580bb0d321e743c781c185be13a2004c221037206f43ae80090b2e06ac199858c80131d7411081b901ea06dc20482030026006c3a6863105c2152c5c18bcb166a2ccc05285470c1614cc5de83a3178618bc0048bcc835b06e407a81b7081206f425481b7037606e407a84090bd209542f185ef044214b42948521035a14c431786310b4a1ed4170855f17822f2c5c18bc917462f3429f81c10ad616b42f987450f261e6432284570e3e335a110c2af057e08840dc80f5036e10240dd87af0c621f1414a809f0f7e17a42f782550f2207042288b88852b03d40dc81b70a9615bc14a854e855f0afc0dc82af01e90afe17b8579037203d40db84090a42004c0de862f0c62376416882b30f821edc15f85730ade11fc75785a507010afe0dc82be8af30bdc0dc80f5036e10240dd81bd0c5e0b4416e87b70bc609bc5d181e30f49088639587cb0af21cac39881b70376088412a82f7037203d40db84090406004c00d81bd0c5e169416880a50bc9088611087ca8e6306e407a81b7081217a412b472b81ea004c010879101aa1d4c05d86168e43053c388c58509ce386a2f2c2dd0a9514ce07a81b9036e2e1c5d38205177d03d629987710e561e1c3c1871101ea1dac19a84fb0bc91c463b8872b0f0e06e40de87110e420ccc34c876e8e231e0c38887688e571d843b883370f0e1e0c27e85e58e421da464c8777063e29741a485e51b92180476b877f026e37843bd4721863e06dc1a4871d9c9a1b0238bccbf0de11c5617087e08e2716fc27747119b3e1d22383c3350b0f161c1a442f584f60bd22a5c1b9036e152a37ec4e513650a3e07c80f7004e05d414746dd8b4e08ac02182248daf04b402f8642882f01ec20b4039842600e2368c61f050e0b4a365c12d0582057a35ac18d018e00a234ec2570d2f1a14216412382462e2234ac48b1bcd0b1e18c82c686a311541a8458589e61612156c63705590bfe26182fe882f00ec66841778a0a05da188c303062104be20b812e8d23171c5404229867a08a2163c2db058d10c61918e2a86d30cf421842e982963812025ce7d0095090e174824286230c441b445ff850e17fa346c28502ca32aa345c0d11ba11a2619b8e5514ad19ee18e81411b9119d616d87e08ce70c746e4465989fa30a2327c32309c90b7616e87af05be1eb230bc1b9036e2c4c58a8205162d181e19a87aa8bc3178413845f78986092a2f2c4f906560d246e48a5d0bf2191c3608ed7026e18042638c3f0e6e1dec24b877313da0db46f287768ba70cac16f83468b93131c3a145a3863a0cdc2ccc4fd1dae0d22274c31d066638842748c308b2f06dc18e834909d229722bcc32d0af113a630086c109d20aca2c6c6990ea1162e18e858989fa0d1c75886bf0d8e02d461286e5033a143406f8449025103d60dc81bb068203d22c3c6c70dca0d2a1d2c4550749135635f8de6857f060c2c384d5057e2da226ac2c309aa2e8a2c3cbcd09aa2dea157c1bd036e0abc31884088b0b11745464579837a06dc6fd82ae8a9f153c5714573836e3a322b7cb931762081c57c40f581ea09b22b1c62f05a1157e0dc81b7081217a45e345599706153e1058b7e8a972e0c5768207174515165768ae3040a2b9a2a0c37f092514f604f8aec8a770b6c173453984f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc7416f8c3084a700140d5816d055e3af46638c6703ba0cb4017839b0e9e0fc406e8e371946094c31081c50c5637542e78dcf090a1d240c443f1863e0cb41808d2a84a7348419684bf00ea02343968315191a094a1e7c5e90b261d2a047c4f308d606ac0c585050dee11ac0a7816d120231ac674808f060d07760ee81aa86ef173476386911a46008420e85930be107760ee835f800a0bb6235814f03ce05b4480830705bb0b740c441dd83ba06aa0fec33310f10776002832d03160d2c3818c3f1d2202d40ee823306822c642958a0718861ad42e281c309ea00ec0e886cc83bb0d2c385865d063a00141578ebd0691035e1a08d2102da03740dd80df0296383c0c4400581ae20bc0d581dd000a0bb423580d70d8607f4385865d051714ec41241fd89f60d642868449051607f441e428b89f60d64145883e85db035c3b641dd9036035e00281dd05da035c1a58703187e2f5409b8e1d0eed077606b845509f614343818c3f03b90bb606b8948853313ec27280bd07e637f4176835f0df107f62e68505031611ac51b836d09e61bdc2ca81fc81af035c0d5428b96ea37e470e40d781ae00141a587030e1630fc32e8c3d183214ec09b828b08d63874361897085170d2c3818c3f0e16197429d8c470e6e25cc0ea86250a52377206bc1ab06961c0c61f8c19026e30f4002816d01ae11ac70d895681af0d2c3818c3f0e16197427d81d5187e3a4405a8c19187a1cdc31a86f11bba39742de895712b2249423e864d07e2169422e8c5d085e0dbc6b3874d0bae13a2002c00501ae209c40b845109f614343818c3f188e20ac5ea81370e6e0c8c41684310c7e13b430084f3092e119464b8b8881af001406b828b053213ec1bb83cf0a7611443a9881c879f0cdc11e86bf0d82309461f8c17033a3a4460c805f014e04f409c844d08a203143aa85ad0cd50dde22887fa8533001414c80d685e311ac36142998a0a062c22684510ed620c4235816d09e61bdc00b428b88a2206206bc005103613ec28687030e1619740d5853b187e311c06b846b0d86209206bc82102da1d446714005800a06aa00bc28b19890016002846b0a0a062c0b6847f12020c1c3108d5d18fe005c006829908ca035c084429989e61bdc145c62106ed07764c38c47129107564af8c471371001622a800508ca1dc424c816d0b9a1414017828b08e6075406580d30036069c0ee849b03de38ba145c16d0a0a240425d86211aba31fc00c818883bb02d420880d3083e1da40a881dd0992143c38286711449077675e897312b20b6c75841d585e2095a002c771000a0cfc7058809051634b2002c16d0a0a001423f847108e607741a081a70da61de40e2862f0be21a7408b81d50eea177a0eec47f08e6037c24c816d1c6e05440ee84c9031201fc28441dd8ec2173414c4005893205b40cc80dd0682001425f81c50c5618bc0ee84c916fa302473f8bf1181e061c654876516b5077614c8760800b127463b83cf0b9a077414c84c916fa2ee46048bf10ebe1bbc34f800483bb173418182f70b4e167434e81dc879f31dc1c2849d0ec213242878b7d17721c1436f8bf10ebe001433e86a10dde30241e7862f0ecd11fe0b68505120211fc25d452587023052145cc7709360adc292862102ee0a2a3bcc19f097d009601289688eef2614327c64f12911dd66a2825689ef221c4c2892f08b213da321c7030e16197432147738d1e309435f86428ee3261c3b7c76f12910a6624c845b12b224dc4dc83350ce6297414b82991d622e2405a8e748edf31244c9476d8eda210a34ec0d31c821a723b6c81b189221223b5c8331032312441b4769831a384a29cc2db0a711d9e5be849d097e304463282c11772001434f806a8ecb31d45dc4761935a261c6e689368daf1b5c065801a8ebf2ee415e8bf085872df425f8c11058631dc5dc475d8bde2eb23adc4fd1ced16e62dc8e4e8eb3071c61147539a5a1d4663b849a8e9f210441e883706c6132422b8bf68e9b135c693474b8b7600823a4c3091491173e0e98ce11aad171e2e785c700411b5e36b801a8e8f039449745098a12143a3a2c3831a8215342a98b368e8318ac15847398d4a121214fc03b053d1cc62f682588e57101412941a78682069a388c39307ca18bc25f46f79b5e1a421bbc46b03fa13a41bb8ec68daf023452046d398ee330462546cd8a0a03dc0dd84731ab51aee0b98d288ceb05c433a46b58466094a34cc46b09e61b4a33ac1670035197e0f48e4886d334cc2c287111d520da2329c691004119462c086288c9707ac0498e508c8b169c7224643863e0bcc6de461d864606522c3c5871379185e2de82188b2f0de424b4587937626342c388450b2e367c48e459786961c0c3858c3f0e6e1abc32e8df11bba0cb4173829712b5161e4dd898d108a161c19a89388b0f0c7c2c345798af2165a275c45909d61432303cc3f14e117ce2868bbb176a1c1410b8dee89d71c0c61f84ea89ef13f432f84f68b43170434185a086ab0d5436b430d86aa0c322f2c3550c95002e1aa800a8b6b0d5432945ad86aa190a2d0c3550d75165e1aa86f68a2f0d5428b458d86aa19122bcc3550ca115ce2c98c8a8a570d040c585cd065a08cc5038d2316320dac0698117186614aa2b7cc1b13d915b61f2857f155d15ae381870b05e626522b1c5a716a9157e35787028aa3) (ReplayFast.packedGroup 6 0x257c18f864914ba13bc2fc844908b6116430085bd098625644ab8a3712a1106e20d83a10abe13e419a8849063e111c18f832d0abe13e419a8dd90c2a3b0c0e38825100e149c36085f90c8e0d4c2638449107e1a7e10e883888370e842af833509f2106a34ec33508aa19221d0c69d0741111e2fc84c310850e864078849095e20fc424833514ba180440683490d8e1b943608c3f0ce613ec09b8647074211444218a6110710e961d286e7088d1a7618e87068d370d2c412469788c203442e686970d1519f623183ee8cef0c4413746758c6a13541a28e3b1d6119be23183ec892713cc24941d988c20762331c1651c7d0b1652b81570589197e2de87268c4f1aa433746078096181a310c011001a05fa025c62100961712310c3b9078a0f1c5814611961a39fc1d98b048c0f2c0458542cf819a2a2201ec03d059d17ce0788da6850b0a140a38d7485b3015416c45df88be0db46d242d9885a10bc1bc83fb00350a0e66e82d883870c0418482830385174e04e85a71b65150604e8e50860b0c7418243f783d2398c1fb8540890b024400d43f781e603c41fb801a84fb05140a5801a836b259c4ae4143890a050a0d9c1b3036a1ae2005c27d0015173e27f8d8e887b392c21e44db8656136a2e5c5bd0689129e2538398860b311c1708cf084ab09540068233060a09544938d708b8b2fe460483c11619129e2518578888b075c222848116d6129c5eb40818af60e542c1808104e115e62bd8c7704e1103e1f7857507cd0bd619282f4861b04b4186438b87160e342bc431393de202a012c44d004906e6431845710cd05d618482fb056100260f486dd00121b540ba87ba80e706e4189807282f705ec20745bb81e203cc00d40a183d202847064101820212ca2a5c32b0a95165e42486fb101d10a645186fb10c50dc627d837085a7172c59d41f185a60b541848285050e07c40f781ad0851130627d8358883f115420f42a589e6130214fc2a5053d165619e865e829b05342cb41fd866e07f22afc0050b0d150611986d4882f249c20b4229867a08a2038c07119a513b619584ec8a5b0cdc6df452986563b5a293c3330ba5063e182818e80e70cb40394525866a0cdc433450f866a2052129c45504a513de226845112f112ee4f7890a895f0cd438944858cee002a012c33b0049092649a824911e911c6196835e88af0cd46f34429804e096220fc44d1051107619188f688230c3c0ca43f18e060d7e39b835e872f1d7410343779c5e378a1b1c04507050d7e6b7860685db2d140858af480a706040c280530ce90b7619c875a85872eb463c83ec856f189c010426188e2189c2ff42079d162f020e8c1d1040e098214cc0451d5508265c48209042608145dd420997e608245da41fb8d1e30940f1cc3f0e6e1c04658418d831a1a6a0eec6110a81074e45a88b91afa22ca0e8c20715d5068e0b085c681af16943a9408f8b4e394a025c3cb077e2bfa012c0ef0eb500160258005140e00942358cc70c2a045c1bb8005004a012c047832d05da365406b882d10521abc29640d79b2a1154286855f13250096047882f00960014012852b035500960258233000a281c1968dff011e331c08b845501ae068c69187591ac60dac2938dc504e609c461a834103fe251c6ca8621097e14340a987010e0630fc370802510fe0a6443e41a38bda16540d640d7811e1154002804b1d2e143c382867101ae06aa087c50502da069a025c08f105e0014025814f011e0cb434c86151bb239846e1852308aa35ec1188e9b038e0c242d281c509d207ec46785bb0bce068a025c08f105e0014025808f021e169422e8a0b119e38bc6f18455034724bc3a3896909f6078c2f9410f80960014047897d0ea63a5c0e8845b0c5e359446780850e8e1422025c08f105e023c27b804b0b4a043a025c16d000a0abc04784550096119474b8bf716fa068c3af82c31bc618bc6b2410f930a3a243a384fb0696043c38241a392ca258c1b1896081a71134418408f8356023c002852b03a5023e1af81d3000a023c0d581dd0b9a05b469085050c5e0b7425d84d709ce034c22e83ed085e032c12240d382da141416e84bb09ce135c15785cd0c56198c6f180d30c5e319c196880703460adc6e7875d1ae634f421442b782da037403e8301030e1d020d1c16d1a420cb415b808d014a068c653829f03110b7615785cd0c56198c6f180d30c5e34840b68c67065a0e5c1c982b7011a006c0d18ca701960fec14f82dd18b90e5e6ae8bad100d0d7e0e98005011e07460e881aa856f348419680dd0dae0c0c61c41d182da12fc6cc874d1202173469080d303a2117439e842f06be1b5a0e8c4710b9a34840e88519072e0e0436b80fd019608620e8c2b707e2037418086a481a70cb40e880d302961caa1f8c5cd004231fc348800d0bce14921afc0cb01f9074e0d5835f03a50dee40e8457103d094e226883e80970dec2ab804a83a706ac0b680051a4214140e982330682069c06e814b1bda0ad20e9c00503560abc75e8253000a0cb42f685e705d232940e9846507e213a411b85bb172e1cc2129c00503560abc75e84f518ce094c1f885a502da3484282832d0c56361c20880dd19461d142e7871107ca13a400d84af0c7202c427844118c560c0474a87411a8238c21f8c005141606ac15781dd046218044128849100e)) (q (ReplayFast.packedGroup 6 0x13c22a837b03820b42069c07f0c5618c425f8d01128e1e54129846504123a7c28484011005004622a80d2801f0d0400786d3002233ec07b8185030e0acc411821b0c6605d4137826d0bb217f40dd40f799f61b4c1a0818b1ca2192c2d38db70c6608b4328803b0bf603dc0e6c29f047209f207bc4fb0b0e0d040c58189056a33a40d081691b4e0e842f380b5082a374c01180a501ab130c4d040a585da142c37486288023003c3698011009b061c1598043013500464da800f0da6161c02680a5098e130c00889a1013608c4317845d1ae6251c6e940a5809a003c36984fb0a161c0c61f809b056604dc18781928137076c68f83910c650136007814b009a0d040c482b500ed01a63818c3f100e365c458400f801e1854307861300d2061404980a3030e02640178c2f013610143188225022e0ca204dc6150682062c1538c7b062a08e406a801b085604d2034c00f009318540248d850682062c01d82a718f60aac2cf40498c1e184c1a0814b0399003e30a860108fe161c00784c310860d2c38187371a1626e2008c80509ae0d2a007c47f09f6003c30981db0c1e18041a0850b002201240c28187080a01a408b80a51b9e364a034c6130c1e1854300858709f6142c0088049012a0e8c0ed8405055a1c0c39b8341031618ac31886a1022e00e403480f708f60c5c31f8455109101a61a08277128e01a2024c6311d4500463818737187e201c6cb88a71bba22ba007c47f0b0e1854300800f098e130c008809b06ad00464cf88331aee243a007c14b001a0044007847f0092067c15a82451902161c31581d68093052c1a08049008610146f54049829606241a086310dba0124370c40500ed1b7658d8ea3100d0d5e006845d06ad135e3818c3f100e365c455447f868205b406e810f02961af40c4847f1b820114215c4d709ce08642f6842a821f348408741cd839a0ad4202854e8d7b026c0c4431389f214343818c3f0d7a0c4c41d46bd89f21434381870b187e197435e88e70e1e12ea369c50502da34840d3814b1c5a0aca25dc4bb13091af64b78c3d12c91a8622e84a703ad18a674888268b3f0c5411c8169031101f60c3807d04f9166e08b827f045204740378599862234ba242c5a508ba18cc30f81b7090a17c20c8cda1032101f60fb807c819308e407883fb019202ca28ec45f16dd08ae2c084be837b08a4309860f037a0c4403781171a5d07b60f6859b045512de1d88c048477183c153823a85db0bb45ef44af89ae1af2026c30905f6013211dcc7b04750ca60f6806f065112162cf8116885308cc1968d3e874308e452043918a3a1464314435f8742210a194cd2f0041078e04b848481c3164c037408d8a2e092404680e103c60ca4012889d095e0d7c42f43298492145c04680e103c6224c3eb89af065224541afc32d06be377a194c31d09fa0cd422b84d50d8214a46128c3f0d42305a0f1c881004a25fa070c08d0a2e09240f180e1004a0ca400282e9066a191c0ae432990c21b0439b842883c70384012888681c3261444b80e105d20b3c27e81e313650ba630a8523029e169404f8463078608c425b83ec81c313f418e80e10e2e20f2167c717135507ee0128516811b145c174808d131a1c5c4de41e396da05c619581fa811b05c466382e90a2e348434c808d0e2e151c49041718a2e0ba46638d210d32261c0f1808d865a157c2e6873b01a20b3c169808d08c208dc0b8859909d20e420f1c4fd16da264c485868f184a0ca40f146558156006a174c249113e1a64174459988b6157a174c2490a2e221c2cc84611a42191c17481b88c8f226c27d852911450ba619685cd0e760344169845b05d2023411b84e90e79166600285988b6b1c2c32e81b88b47214c426420f984a083c0c445998ffe308443145638e6a1cfc612865b033637cc6f841f181a2118434b85a7013a150432a8b3102522cb4312817310120be40f845178402249220dc4c308d204ec301838b0b6a39cc30d85168403092449e8201065a24bc29286d30b32106c495827f1cc224da20dc249127a080449785250da6106c299832d06be1b0429388ba883716641968563083609fc73086468837157c20d88108ac7157c15c841b10290e466cc874d097e10bc1c885c6840309242d181e79bb2079c41a8563040206aa2d1c6d3127a24bc2d189368b330c7c2cc46d38492219a366cdd903ce20d42b182018a8202741008db08d8714a46f346a58b4a19ba350c30d03391926228850c87fb30fc1fe430d80be0c340c9464781c6204a0a1c0330285122e12481aa86a3122c1d5424986a20924497435186a209244a44039971230345f88c0916b6158401c461788122ce45d6459f8b3e33da2fcc9ed19fa02d430b435183520d421f8cb2d0be10d46124835113260cb441783f106950d4641783511215168629f85a0849306a4124414988c6052222dc0d10b9a39d43454149813e374a099ccff029204cc674444788a2269211ac2351481109619a84248743365c48d42af89f23672124c3a1124a205412482af0abe106e75e893d063e13e46b685f90c8e29742778935098e130c22486010b7a24c451b8936855f0cb40c5833f04fe0d3c352892901e9092640a893d055e161c27c824911ea368c55184c7098616f44988721126d0abe1578ebd183e23d21d0c3a10abe106c40d84f9066a) (q (ReplayFast.packedGroup 6 0x1346cf891a809b010c0d48842808706a4026800b008630fc381834b105d01360d4804d0492311c61f870302820d2c2878672809b06a4027800b0086013461f86c10e060d2c7698587044e05ec403404f8016010c61f86c10e06013429d869a809b002c40d8d9f1205010e623881b1b2e240a008c91b12e6134c4d6400f8c423acc63880da80170354008800b051a003c04682490402010c36684c31135010e27c850b0e16197422b888680230354005828d001e0234124885b00221b3442e40118b6a3b4a005c043051a003c100808d009a0ae406a800b051a003c04684c3098e080419d84f9061e004464c809b1a16180403b8987130a1fbc4be4011851a003c04684c704020cec27c899308ae19cc35f8137184a066c0a98189013e26a2005c4f90a161c2c32e84570e061cdc61f87010676092c0aa876301d6039c117830f0822004406089930c6a342c301800a809b010c146800f011a080406a86cd009e130c051804c81ab0a34007848a81470c7402689b900ef115c62080a2809f0cec27c824b0a16055c385865d08ae25a2021c28d001e0234124890b063a079c0218cb4809b013c4b24043893a0132008c30f01323a6475a87c90285003e02189b50c2a003c06e8011014a027403b80d503da05fc09985230b5631a433740dd81a606aa06ac14f0c2a05d407981eb04ea09b41808e6081a71a6417440a5813a36c204dc7350e7e309432d809a81470cdc27e84d50132137204dc19b0133309431a819d03660c3203bc27f03d2398c6c18e67003603c411c86d4809f0ce40ab85f7130d013648d84c31239010e007804310c6010c48d804d051a010c027890b00be0cdc27e817109861324034819d0e06037c2868449123a2444690809f1ba60d64094839300aa2462026c04d0086203a034c32b187e1cdc6f4819280bf0cdc195863509fa142c175824b0e0630fc39b801d03260654186863f0c8204fc053853f08fa0d5428f871f07ea0fcc2e0404f9242010e027804300d2004403b83bb19320c9c00787030e1630fc39b865d1d6a3a646858641016a04dc30085bd00920acc02f889680ef013c007888680d3013c00788a2809f010c27e850b0e061cdc61f83271d6a3a644f780b5026e013c75b86410c0216f465a8011056601a44c2896900bf11842e98e1e801713f428587030e02092c3b1801d0d72017c0054069864e13f42858703187e1cdc3208eb5047e18d4380833904961ae415d8bc2809f010c1938cb51325010e027804d001e01dc3fe889909861324442889d111a3484021809f0b4a118c0fe8dd3072601a4738889480ef013c026800f1136326426184c900ee223c04f84631ba6026475688811126028c29488770a4e026c4284099813e118c2d283ef1ba63484021839300d213ec43e88751a8214a4293822d109d01de261884500861fe46dc81fd0d85013e007804f1372003c02784fd09861324008807713520cdc193809f01321622051c229037a121204dc64b03da31a204cc09f0b4a19bc33e89bd1a42010c1c9897700d20b7c6a0822d11e101de4c5897b1a42169404f866f072601a42548982809f13f403b8987066e13546128c17033a0c9c14687e7009d01f604f82310ac635fa03bcc9909fa130c264852903560eac4be898d013e16943378d2107262614034c0c91b56006a027ce6f061901360828010809307f41a440438c4a1aea01cc947045607fa008c1ab001f06a4007827f02d632ac0fa8c930682004403f81871c460bec3ed89b50b0e13ec01c82b3106a208c76d8aaf0892179c286827308ba1c0c06f8c3f0e6e010c261835e808714242cb883e8073003c315834e8023003c1a7827f02d6324c6c1834103161f6c36889b5031204dc0a2814b04fa069c0dd823909c2138c14f80b30022036405a84fb0b0e18bc2cd81b70aba064426380d480230aa412e400f8022003c1a0818b0072028c0c3802f0086148c0e782b302ea13d4411821b0c6609b413781a50bb216e42eb82208087003c01c81850022028c04c810f0126320427d858708ca0d040c586130c2a0d8c129850d0e061cdc30a860f0c2618040178203051a18ac31881170be216f43ca863b0476267c2978c0917ee152460040398022003c01c8cfb021e13ec1a0818b1ca2192c2d38db7045a0734087858701b20d0415a8175031209cc0b485e701660fb40848e9b073605e42fa88330986029201cc0490023003c0218039009a00e40078043136a03641a08077028a052c0c081bb034e026c2708ce1016609f400885e30ae5004604d84fb0b0e0d043198391070601f4232804f02f20044189850d09863b34034407d87de0fac2f38395191501de1a082b5031205d403b404f868232044a383990af603e413b4039809e061c3098d53136a003c14c81850086161c307862b0c62045c03e83a301a6094c01c40d388920f64222831280fb13ec2c3846516e614bc07b83130a1a00e426180690752084c604404f8c1e184c00784fb0682062c31880d3028a052c0c082a905460aac0dd81a7199e138c0108315047209f403e81f7072a35cc034804f0a19034e309800f136a010c27a834103160ad40c482ad034211dc06986e080730c4c261803881a70d040c582a70542076c6678d3a808726d406c834102da0374369810f01be052c15a86bd008a010c06940f7883e) (ReplayFast.packedGroup 6 0x345405886a5175e05ba027c1f703f6001c75e81ed013e02843528c650a821a140d484fb10e20c740ff80810a1a0d1c38e804e83ff0c7438581e50cba14ec1a382e1119507de0fb81fb8352221a0fbc1ed013e169423181a901ea215404f86a5014215046c88ced02e6189429a8d41091e06220f6c4fb035221c40bf85250a1a079445141eb866e0b842c541e788c6031e19e8233013e052c063812904da07cc01340c781e603c404f80c7029616ec1ba8da5092e0fbc0b98da90c5a1d320f2c3230e061b2438541db83f625520ecc697004a2302060c0c11be6092a0ebc7350e7e309432d819d071218720e7c92f004a26120e6c31d067613f45b680ef0d1e0bcc38641c1914609e443841bd928e2eb20dcc31918a106862e6868b02aa0344691419180ea0f9a0c7c2030c2d05ee27982d882eb0cf46834171866e1c52075c59d01d505be230845a82ab1a5c0ec40cd819a10a20a1c517124503e611e8006811b0a3404640cb819608d207bc28d040103d610182c281d7178c1e740e7843a0db4224850d0e0630fc39b85f909b5037622c8d9a81ab154476940c189fa195c28540ad813e02862d2867c81030b8416d884a809f113444a404d86623b4a008c36f01ea0302003c04f01ee001c0d5804f009a020406a800b0022013c27d804d0102107423080df01e613cc4c9821d01ce0284286814b0e06199c16c40a181ce0b744b440818016013c3b8404d809e001c27d800b10d2216c040804d06461184442821d10f611442868703187e1cdc75a8641086202d42de8490809f001c0d5831d0022037c32c80dd000e013c05088970a2202b2050c0dd000e03e427d8191014205d436040a188a214ec113844d111221d4050884e809f001c0b7804f01bb001c431404f81d6001c27d81430d8e1b943608c3f1d2202d460c81370a1a118400580dd009e321c2a18d911cd2168a0a5c1650509050e1138007063a01242e988548283027c2ef4011800e00440d5408190b6367c3fc40118102004407bc14109750356027892f028625f2008c0810022242c23080071b2a002c027894901aa039e228897c81ab0c9c005850d0e0630fc75a8193016a039c1498bc0815b052c42b40818102001c2928155001603dc04f85a50cfa150c6c880d5015a07ec01284c10c861a5447940ad815a238411386bf184a05165b6893481ab001c06a889702e2130207bc08102aa001c0d080f7004a05ea07bc99b037a02b6005895681030514008815508c6027c0948eb3016a001c00585a51ba619f40f280810a860dcc06d818f18d2364405680f71d221a046128c1702a60f0c246848f046213a431c84b281ef002c27d80f71d2230fc3608703044e1434226884e834f1304436414582aa069c0dc81c1028a1304380870b0c86309432e8c17044e14ec0a988af0f7624120a2c4fd121a051448b41c189fa12a44cd84fd06a219220dec4fd028a26ca0dcc00b120613f400584a912ad069e00381a190c613ec0c884511112326444641918a1a05d4381417f889a11444444175987e27bc44b41718e061c2c32e886102e20b9a0aac01102aa05d4027817b0286151c488417b89fa145c49e8145126105d6003815502df0044279804f02de06e444f88a309da1b020b7c4fb02dd05c6179886482df219c44784c7084905560088155009e13f423080c9026a30fc381850d066e1a04612819d182e1b04005816d08a2111c4a887530a7625b20b6c50d0a16172424f8d89086a1ab20aac0c908c2001c00584fb026a30fc36087030a1a013c0aa8451111621ac3a9853b10e505562e4888e826b30647488137016a14c40948091012e061400d828508de04d4180830915c1052e1b889ee828b190c32440e7971204a404e8b3880230044073898682870cec07784510eb5039e00880e6828330fc09fc70309822612073c00b0edd0136003800b10d221fc62488848023039c008804d021e246a099c77316d901360058902802304cc087804d002226b4288893680230cdc00889ad0ba61c54473404d821e01342a38936809b0cdc00589b9009a25cc2e981d91cd2239a026c31d04f60132099c00b12b20cdc27e800b0d86257a087c3370cf503e600580f790b221b464c886e81cf039c075c00701a9039e00380dd9136312445140d5801621c2060c16f067a198c00d40a3843231aa03bc4f3092a125c2378379034d010e27984f107f6124a003c1a9000e094c03b8d9f09f60302003c0430352001c00b858680ef06a440780a304a613ec03b40a3808606a40038845002f05b40c584f308d6141400b85c307f21c22003c0a30352001c12940a38146001c27c81a90183002c407891912060afc28640a389f2028a03bcd9d00ed028e6ce8007035201de2868703187e27bc41f400780ee115427c80770a1a1c1436f87030e6e30fc38080a3008613cc1ff81a9001610742088193016a02dc05c89210c6a33f431f84db0b7a14fc233821906d21ab41b085af0b821c7c48181390c0a1e7c48885ad0716131c00383cc814701dc22a82af00ef06a440781a90086002c40d80770892114441c821d109101de41784f90a1a1c0438580770e4619744128457044e05ac19f8815100e2a1464981e90f7620e418480df070e317c137409b8a1a1724224869e80ef1c2c32e853b105d013e04f8294809b0b6c33a40438086)))) (q (q (ReplayFast.packedGroup 6 0xa343b681e501350076057824901820004003855f009a13e407c808107fe0c9431a882f0f9a261c27985cd0e8e0d2c381873709b618fc320846709ce1814304864d0b0a16bc4be85c1003a1c7c2ea858c810302bc12480c1064a0004046858709f202cc38380af04920004060808d0b0e13e40598335010220fa059c0010165031e000808d0b0e13e44d684eb0ed903060008993109202bc12483190e0d02ce41780011d12261406e861c815f00040d540a78376032c0b440a189f6130c234841b071a0564256408d800a001a040c1e5098101f62b5834a809f306c30e4025845e375a009c323051a06fc34289f70025007626383a48033325c0bc401385362f52000c0070032053c00980070002007404f80a1004a3504726813e803b006400380130002013c27e84f70a1a1c0c01286af065a1dc2009c007003a004c06881a68027009400e809f0002013c27e8463014216943528361070a26142a5844d07e61c8c1858013088500760038019029e001c000804f09fa13dc2868703187e1cdc00e80258002264a00cc07d004a001c040845f0031020603e8081004901f6003804f0332009406885cd08c2029c5d785410a620fec68a40258002073c027401d9c9a05fc6f84019811a05ba000c007004a053c003802504660004059809f0142070400380250166027c02783370b1613f4060850d0002112400e86a504aa02846a084f50b4a031c03e85630afe02bc72e83c30b7a00641b585f104ae040463440c7818e0b842268954818f113446f40c18e021c0c6128c3f182e10ec60c40b3804a000402780070166112406080cd0a6601cc50380c7198e348408b85bb04e231dc06984710d1e305c0a984bf038a18bc2f840d3889a11444cc40c7866e13f409a847106ca1b047508527089a25c2060c0b308a21262059c00709fa03e473c850d01be1c04381870b184a30fc32e8c171d2230647438153025a02d409b80b3025214c4048809706fa017c060832d00e6281c69181c30562183c08b81ad04e2164c2bc85810072267c6088bf7180232f460440c181f2030402fc703187e30643808c25182e1cdc19b831d09fa0794685805f09060262060c703187e0752059c1270165017e19b81e500bd02ce27e850d0e0630fc60c8137041e1c02012c001009e001c012835b089202cc046c09f01a217342d286a5025217c403a8b5f093a02340f840b3809e0004012808182de001a012c337063a001c1ad8449004a027c2d280c1003a03d4040808d01ee130c22682ce8103001c04081d90a2d020619b84fd03ae074c0e6810f137100960fb835a803b072c2d48c5903920e0a000c007003a000434c81f08003009400e804f01661124003849d08f20cdc18e810501020e8c04f80c70b4a1a9406084cd0dea1bcc334871b0002080c0de408181a602cc18e816d0ea6040c04e81fb05c236f43608081026b11344d9410388920cdc18e80070b1603040f582db03f6072c32285a706fe0772012c01d093a001c04681f1009e007401284790746127419b809f063a0d6c22480c1099a1bcc38d86f50cd204142d280f5000300042c78af6804b0d6c24e808d063a13f40b681e70a16009404e81fb05c236f40a286be804b0d6c224800703d607ec0e586450b4e0dfc0ed401d800e00940a78007004a034402781990a0e00a400e84490206027c1b68141032204a2081c04f0332141c012800701a200a400e8449066e13f40178135013a04a406f819d0d1e30fc60c8137031239ec0818ce7003e39b4021817b08da171a09ac449004a001c053c4f301a2173476a8696803b001c06883ff066e0c7427e80f9020a39e428680df0e021c0c6128c3f182e3a4460c8153014e04dc01980c503120f0c335866d0122025c093802f06aa1c9436b8c870a2a144c00e846f082617045604025809e00940598135013e16943528ced0a822eb40fd4135800e112419b831d0a4604d40b682db05c207ec04e83f70b4e36440608c9703bb012c226896a82db1134228894a826b0cdc18e84fd1b7a14b438686bf0d821b1c04086e5089a05b44d740b3800e08cc27e8e790a1a037c3808703184a30fc60b8e911832054c05a813703120f0c04b812703ba02cc09a41dd89ce13640ee8e9a804b013c1ad8449066e0c74012809d0a82169c6c88ced01821a9464b81db809607b2012c1fd0a2e076c04f85a50d4a33b45d6802511c1076e28b852303b602046ef41fd86b607dc04f81eb03f7113447041f788a207b6226899a83cf1c040a2cc25089a05120d3c09f08be0db4152851d085a103c306825a8103001c61f87371c9a05fc60c404f800e013c0d4814f0102221a0bfcd0b192e29e20a7c5cd01a211840d083f70a82169c1f885308103001c02781a909f608cc040809f0142228c0a78d411c9a1c0c286817f1892069c0e0c32d140e37fa0bfc44d1121053e02781a90102228c27d814f0352113444b414f800e06a42868703038207940f381fc8103001c0d484fb02fe1434381814f01021abc19688711892226a0a7cc3f183204dc39b8007010239346858c9714e902060d488a2809f001c027832d01021cec18482371cc205bc04f85a50d4a176c6b3408183520204291814f0c2a027c35283c3015e08c2040c887063a14943238348809f001c02785cd01a211840f88697035202742a0853119da) (q (ReplayFast.packedGroup 6 0xfc03d81050156042400f838302a231940a5801b016205dc20c873301fd05de028801f0ab60e0c2c1803f18ee0f4405580fd021103fe27881a501fd054620c8189028e06ec0d540fb892a350c07d40fd88d633ba07dcc83090d007e00f801d0a85007e0288c7706da156c2c1803f00c202ac0e380fb003e05441e88109020a0ad40d540fb8b0600fc1e88109020a01ec00d81d501f603f40bb826b0d2213a20eac3d119de0422055c10500a2249c2c1807b0ab600ec0ea80ab0036075c62d81d9082a0b2c63441d988e611d403a865283af041465141d580c201442c1803f18ee0f44176841703ae0e8c101807b03a9075e5a38af702162f820eac58f0e32321469b81448097012c1f7809482e32dcc0b841d3870e02520e7c5e316be050e1f681430129008e1f48023012905e60bc8094832b13cc1958c3f0e6e136c0ca8cfd09ce197a061c5bf13de030c20641cd8dde083435141cb8c6a0fcc353899c83930074051407580ea2d7a0e2c323063a03e2081c1010116040a0e0c36107dd06be119811f024a1784021826c833b0c2470a4199803a193a0cbc01d0ee106462bc8d00828706440ce8199035e2c1a05fc33d050502060408b691786129c72b408b817e12e404588010d55022e11e808b038902fe05f823d003a038c1908143011607040cb86870d520716123810e83830a5c0878627048d050e0e080e3803a03da057c0e302860b8405741c185c2032a0dfc077066a0282010c5930b3a00820dec63500f906d661e80a6835f06741d78b0e834f2e247528e5f15d106760c88199078a0eb4584419987920f1c25b41918c2239fc1e583b51805062e74a8b3e82ff05fc7678af482ff06bc1e083b5179d05ee72d817b17b60f2c5ee417b876a0edc5f1404d809a187c2ca417187320e7c77a40eb862203aa0b7c3fd1be101161f080450701000600081b482db00042204169800225020b1c001196d056600086b282ab000471e414f80021b3a0a6c0010fd9051600084ce82830004265413f8002134209dc001136d04d60008988826700044dd412d8002220a087c001131d041e00089808207000447f41018002254a07cc001128903de000895c81eb000448340ef800223a2073c001118d038e00088b681bb000445640d580022322069c0011199033600088ec8197000447740c780022392060c00111b902ce0008932815f000449640a980022282053c0011361028e00088468143000449d409b8002247a04ac001134d024e08b831104e5008631b86390041023e6a689ec80870bdc5b24035800226fc4ba895d0a7226da00cc077000b00041668001011e00144ae88ef13621a5c0aa8e69123d001600081a90a0e32dc04e8d910a82169c0f08ced0d4a006400281b512ea25744dd88a104f60b12002c4611b2200ec0a58e6d000a05ec01a806f08da010a00cc0010032265a047c001137e06a40478001035232dc4ae89bb114200044778171123e0b841f985010c6a0c740998eb1068e0d14296893b016a101c35f85bd04ae033c356849f17d9023e000831d011e25744dd88a10d1225d2047c001013a26ec45085d30a8224ec676808f0d4a269a047c50116da0fcc1c3844b01de1a4a046c50314d9012e303804b011a17141de8bfa811b0f24749408b8002241c732894480fb00044df407780022642034c61f0bfd017e19e81f319ba360a026c28903d2023c08b401d800202a2009c00112e9002e1d1808a800b024c0f78e5080030014057801d001614ac11980010682062c1968b19140e045c1398d630b7a013427c82530a1a1c0c39b80131cba0c7404a4013800a013427c80af003a002c2958001105e26142758992800f01bc010859d0be10016000801d000e00140268013103625240718871068211541a587010e061c1461f87370dbe3a4460c8c3d016a00cc05b813712ae17344af8c431a160be4300805f12b234cc0b18e2512a2129c1b08379098e0e1c1e681bb020e2d0202fc73719fa342c29f86350dd6004c3d9804d09f204ec23e860300d2173c2d7838b01420bfc2558d591285004e000808d00be004c03b804d098e026c051807d12f9028e279804d09f2039a04dc08d00be004c03b804d098e130c0038005003a12644c385a508ba2cc41a585d90e0607945578e4d06661a145428972811b017c0098077009a131c27c876d107213cc073405f802601dc02684c70986001c00289b9010226a2009c323009a13e404a801300fa02ca009c04d09f20c8c04a80770986023400380f909f2007419180b304a61434381870b00be079439b82f31c9a19743ff82ef0c7e028c0048601002502564d9884901ba1bf2046c0c7137102061b682950b4a117404a8b3116be0f9203bc0010102023402687430e0630fc5ea81370e16197439b832309f2001c00e809b1a16180405184e5018233a40a684df08de06ac0538076818302cc29d897081470a2c417409b932614ec4bb408d81020c8c00e8007009a1d0c3818c3f0c3a2f5405a8137011a026c4c986fd01c61734451825701460024067409b803a30fc5ea873705e6342c72686010522004c00481aa811b01343a1882f0ad62122040c04d01aa1d0c3b8856b1371013600380010abd00760578001003a0924497881500fa24f200ec001000e157c04080af0492030400e83350d3a0004003855f09f2) (ReplayFast.packedGroup 6 0x12945c383d11712014c0288479165e2e3c29b808319da2dfa029c0590156011c25082170dda1bd433c86690d6e056c3cb82e505c6042c73540478cfe051201bcb83002a2b8c0168b5d00b22e2c3178b95199605b41608b87006e05141e983d70dda1bd45c28b89185a19e4334803100d61b2c0af808716fe2d44095810d021601ec5898b2b008e195201bcb8b002a2b8c0168b5d0c5e2e540b68b8717060b0463b8b7f04460b5410580d4805b0054571805d171600545718037170a02540168b8d07ae2e2403c803100e22c4c086805300ca021a029c067040600545718057165600b45c6805b16fe01e43ab803717162e1404a83d7171201c4589810d014603c40298cec80e32e2c00a8ae3006e2e1404a802d171a0f5c5c4811b00e20054571803117160254043805716560464051411b971600545718037170a02543328c85028204fa033cb8b002a2b8c01b8b8500f202540168b8d07ae2e240338b131b4a12740a286f50cd21e5c038c10b00e1019e04a810d0f2e01963328c85028a12746d24037805a2e3400a8ae3171600dc00a8ae3005a2e341e9805d82fe2e1a01bc0f31a6a2e1a016c01515c600b410b8b82805b017438d802d006d017600a8ae31716052c055402d802a2b8c01681ba806f1bcc16b801515c62e2c055803716fe0514005849d19da01745c34037802a2b8c5c580ab00b6002a00ac189006e0f545c383e1171a159400a8b8b00ca2d740a286ed16f2019a032c189006e0f545c383e1171a159400a806517122e2c0d289f080cf00540328b890312054421c843700ce2cac5c88b7f04d6046a0a0c481037500de5c2801503122e2c01b8b1302822e1c0a781a500ca2e245c589f116ba10e4038c0711655053e0c48065170a05041f28b87171215c45bf821f02fa10e4595414183120f6c5c68b8b030e053c5a84037970a2e2c0c48015006e01945c48403028212040c041418282314c0b0401580ca12742c88b8903122e2c0cc8b8707b60f5403a8b8d170a2e440a7856103622d44589801516ba15b466541999a1e2e2a032c18917160f8c1ec83df171a2e1c5c2814f16a206645c5818907c62e341ef8b8507b22e1c2b2814f16a2060c5ae814500ca067a0cccb8b094a060c5ae4189971606245c380db171a02fc2f78b88831334040c48b89171615d42c18b8d16fe051c0c28b8516ba2b245c7853701062e0a0c4cb8b004e02945c28421171906060c38b5082ff2e2c0798b8b031205fc1018199094a2d7436c855882ff2e2c0e1817f030201745c58b51005a002c3328c8503462e4c241813e8347062403f83850c5a050a0bfc17f170a0f740d141c396ba12940cc41a3971606642528b5d031201fc5c68b83045a085c36c8b7f03461c6c16b8433037706045a841a397161bfc3158b92833305fc5c2805d00fe2e2c0cc83dd03462e320ccc3851716050c0cc81a58db632140a241a38aca05140cfcd0d02a106660a885690bc62e420c4cb8b02da2e520bfc38500fe0d841f585ef07cd05f62b4857117221cbc5bf417b93de026a0bbc09b1932029a0b9c04318d9059e5d58ba701622e920a2c3a3028905861d1836682830e8c0a0413f874604fa0a8c3a3071d052e1d1858e812b0f0404a4147877e0252042c085012904be22980948213112c04a40ff877a025207ec3c7012903ee262809481e70ed404a40db87660252068c3b1012902fe1d6809481630e9c04a40ab87960252052c3c50129020e2b381cc80c330f40cc4051879604fa022c54d008900fe195830c807702540bf808302f5009e1dc8094803f05f407981f3017d006e23481ca801f01442ad807b0b0631dc01f83d1003e003c63280fb0252006c1c1803b0296009a01dc00f18ca150c2ad805100360e0c2c180fb00c201ec59280a4803700ec028892718ee0f4400f8583007e03ec094807b082e034402a84270a8617c400d847318d1006e20a82fd1685003e00f801b18ee0f442c1803f015602c400785b30146156c09482510ba1003e2ad8051007631dc1e8801b003e02ac058838300c2160c01f80fb0252108c12881c301b60f442c1803f025206a41c181e9001e36c206dc3d10252249c09780db0be60bdc07e8489090e0ac207ec4b51b6103ee00d80a28163160c01f8427016102ae07d855b00a2105c63b801f015609a4132858300f603f42a78cc718d103f61348265003e006c028807b0ab6077c12680a3004e05842a740fb98ee006c00f83d10b0600fc058c129014502ae1e885f0803f014463b83d1082e03ec13585f10b0633bc00f8d4101f6098c133801b00760144493855b0b0602ac05880fd03be093c0d140fd85020a7c6c540fb81fa007c6a080fb0b9a35042a18583198e01ba07ec58319dd03ee2ad8c77003e350407d80fd07a2160c6778c650b0601ec67984af04be10bc25e83f9056d03f6632858319de18943a640fb98ca160c03d8b24815712c425a8412803f007c028801b0156051c058c5bb014502ae03d803b00a2249c055801f091e105c664858300f631a405884b30c65007e2c1803f031200ec02889270b0602ac03d819f003e03f407d401f80a231dc2c1807b003e31942dd816718d102ae0288c770036160c03d848d014602ac2dd8c6902ce0f0a055c58318ee123400d80a318ca007e1e1817319dd006e01d8051124e31dc1e8855b0b06))) (q (ReplayFast.packedGroup 6 0x10d421f809f03222f62009c01d00fa01dc0168013063e140c2968157026500b603b801d004a01f418f83470d7e309404680df0d8230fc281852d02a6005c00080a3004227b405a85310252024401c804f087a026c0bd8051014d005e00b801d801202a200bc5030002028c010807d00ee0c7c01281bd0012005c11e816f00923a0c00986bf0d8230940d98c3f011a3a4406f80e9016a00cc1aa85310cd6032c06282df06a62f0200bc0010146008400b809d151e032c00e8409004f354c74285190a3632b200ec0010146008403b807d10460e7400080a30006027c18f8027003a01140ca805c802f00040518021001e005c065802d0b4a005441a820703a203f42a2402d809620d46b9400b80162bd40688bda801f000400780a2800f16742c980e1022e1664003400f813a00842d3800e80572f045e180a51789009e00184090fc600ac0168027178608145d5402d851e2f02015cbbd040a2e92012c009004900a60848106803b01841028166802f35846328a8f0285002602c8001802e16940238185020a00d4000802b025a0024016801d02d20e74183858703a62efa00bc001005604b40828035008e0024016801d02d200a40268031002e2f145e18b7301b62efa014c105000200d40878029043a00da014c04700a6041401a8001005604b4004802d003a05a4087812f00522fc45f980bd028e036c0838beb17de005c044404780a60004015812d021e041401a804700c6112401480bd020e005c2c381d300ca0004082858703a600b40698af1094e31dc2518747026101967608af080c7011c029801d005a0004015812d0012018c0328ba1128e002c176406581a60054342854480c7011c00e8001005a034c0a1804b18ee1a1409781a6808f0414023803480a7000401680d3020a00d403f8085008f0a5401b402b820a33e2000c10519f2038c016804700fa0c7c021801d02d20d0c3608737187e1afc35881bd020a00d40a680a90026000461e8df113da365c67e8d0b002e0bd409e80b70a7e18142c385b10056186c0294047801231f2021c16300120552016c07718fa00240aa807d183e00740e281bd0b4e0d246b684ef14ba1afc360853f0c021ac40d98c3f0c6627b430c80b9016e004c07b802b987e37c409c82f5058e0b242d880630b821a0c2f24029869a27b2010c4610042112403e80a70186026a012c15902c604b2010c02508c211240928127005a00ac0658397065a00c463b804704fe01940bc827f005217ac2bb8021008635543688738808f0b4c01881f91ac200341bf8178805704942f38127023e118401881af18ee00aa016c127024a0094230802d035e00640658077037e00c424d807d02d2011c0338bad0e5a003471940678b96095a023c031008e325c2f68256808f00c42f78178805b179c093811f024a0094230803118ee00ac1bb8018805700c40b9802d0bd600aa012c127004a118401885a71b2200ae64b8178804b049c0188c771ca1002603382f102d606a4004802500ee028c11e81c90b0e03dc01582e1010201340238bc0804b002403381a905e2028c01280b5017a07242c380a300ee029c0df81c50b9a34cc05080e5025e074c03581130ce21b141a4406b810a032c2d3817117ba02ac5ed4025837e06a40e481c500fa023c03b4009801206a40e481c5014606f403e80250176026a012c9ed187e1b0434386a9037e03dc03b80a101360d0c1218024801306a405181c9001203dc03b809b01960b8425c406780b2041401ac0a3032e019c0e4803480cf072409d80f700d606fc0e481c5188e30fc360834900cd01ae0e481ab0012019c07b813b01960c1417082ef053a01f2033c1970145019664b8eba8037039c06080c7019a037407784ff0c16006a030cbbd177e02c45e1405d8d823a0a024cdbb00910106020832f0319005600a8bd317be03fc57a405b811a02a2007c5411b22050c007804a80b306a405140578a460012029cd0b19fa365c2d04051863608f419b8e8309de1b042de8c3f082202d4120842d019e000a027c2f719b501360188464806f029c05180310b4a07240e2844f006d011e22780a6806f0fcc05e84e50d0e19c43718115081601fc0e0403188ba029c23180a3017a118c0e4803701461174018804d008e030404580dc809b03d40458106808f118c0e4845d006e028c018810301b20b8458b403188c600dc22e8449019600c40e480a3008e03e43a3804e808f07240e280a3009a19c408881bf008e1b0461f806101ca02ca023c04706863804057404d8d0e1b140308047820206e4059403188c6028c22480310ade01f2018c45d014e037c23181c9038a00dc051845d089213943438671022a01fc0238169167a294c018404781be0cf42f38c6c806f118c0e484630146071422e8037150a06fc03b83490d8230fc0da403788c6028c22e800100ed00c606c823301d900b635a82f718d900ae04d804d019500060aa80a7000229a200ac01501fa009c577401595e602545e8400b80162bcc0798bd8801702fc07e8af080070054571802d16ba2e0c01b822d00060ae415e8b7f128e0172001c01515c62e0c01b8b8d042e2e2c055802d16ba0164001800b0cc219946168c850dde05145bf849d094a33b45c34003802a2b8c5c18037171a2e2c055802d16ba0164001802b00622c4c5c28047093a) (q (ReplayFast.packedGroup 5 0xcb400080a30042002403b87d1003a1a3c06f805a8007000c003c00f000a38bc00b40038032001400780010146008400180070016009c5d6400b906a16944118014800f20d463c80070046347c0068756800f01b46a940038032001400780010146008400180130426084400d8c79000e2bdc0918bdd1d8a15f421b8be6800f0014007801b18f2000405180030026006410880210b4a001c0058af28037000c0098019040a0844204800715cd006600780ca800f003c0028007002e164c762862f0c62062a009c00300260064576801b0b4a1ca402280608037000405180210056000405180030a7a00660078019178a085406540198002028c0108bc10b4a03f45e14013800e003c4da4011800200640514007801e001400080a3002e38bc00c4005800e178c00f8001014600840028013000e175c2ec801b0022129c064800f03420cf40a1809103c600bc0b2868d04ca010465d8121095d004606480210b4a02b464880108037001c00f800101460084009801b013e05240e7807500bd006e00f84a70266074c00d8109014d006e00080a300422f62003c01f0002028c010800500260cf42f8801b0c5e1694760817503e6198c0038025026a00a40e98bd8804b000405180050042004c2f8801b0c5e05d40f9833d0cc6001c2f981e30b4a015c01d40078042001c02a84af00d1007e00080a3004200140098625003e009400980d70002028c009800f0bb2189419e849b10121d4c3978633050e02b42ab8092804b17c429085930b3a001400986250036098466f80ea8037000405180210c6217c2002c01300ee0004051801b03ea07cc002833d004206dc03780c90cc60a1c0f1880918d217a40a14005803607d419e80010146009403981ad000a0a1c404402582ee01f200dc01b0c4617640ba401b867a00b40188025003618940ba40318b3a177433b401b867a00b400080a300420094137801b15660c42016c61f1c91009600781170aaa1024065401b8002028c253833d001e00841378c4b04e205d418482fb0b6e067430f81b70c5604743cd81430aa6063c0c184970035007600480a900fa0004009831f014600944f68193016a04dc094809d012e027c04881850ea6001413f801d007a0bdc181835d0562096430085bd0c7a1cd46128b6d01410076009800101461d4c002828d00fa34a430c802d0d7e0072016c503063e010c0de8c250dd606cc046819b007e04cc23480fb03a612aa012cc3f0d820076021815c8027004c00e80170002028c010807d00ee0c7c01283490a060c7c00080a30d7e1b046128c3f0e6e0bcc046819b13da37c4685809901be02d423e851f0252) (ReplayFast.packedGroup 0 0x38011000a005c13f807d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21546 : (runProg 6 (evenMask 217) (s21546,get4 s21546 0) p21546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h46 h60 h63 h64 h76 h80 h88 h92 h103 h108 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s21546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z6180,Z988,Z988⟩,⟨Z1936,(R Z7769 u108 108),Z1936,Z1936⟩,Z2946⟩,⟨⟨Z147,(R Z5262 u96 96),Z147,Z147⟩,⟨(R u93 Z1286 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2151,Z3451⟩,⟨⟨(R Z351 u103 103),(R Z5441 u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1489 93),(R Z6841 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2395 45),Z3758⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5720 u96 96) u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1762,(R Z7494 u108 108),Z1762,Z1762⟩,(R u113 Z2616 113),Z4292⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,Z6240,Z1031,Z1031⟩,Z1966,(R u124 Z3033 124)⟩,⟨⟨Z186,(R (R (R Z5306 u63 63) u112 112) u127 127),Z186,Z186⟩,⟨Z1342,(R Z6544 u108 108),Z1342,Z1342⟩,Z2196,Z3505⟩,⟨⟨(R u80 Z390 80),(R (R (R Z5508 u63 63) u126 126) u127 127),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1505 29),(R Z7017 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2510 113),Z3811⟩,⟨⟨(R u80 Z757 80),(R (R Z5773 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1817 u103 103),(R Z7550 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2667 120),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4887 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z6368,Z1114,Z1114⟩,(R u39 Z1996 39),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u14 Z264 14),Z5343,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1370,Z6611,Z1370,Z1370⟩,(R Z2240 u108 108),Z3615⟩,⟨⟨(R u14 Z478 14),(R Z5593 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1593 93),(R (R Z7109 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2528 49),Z3879⟩,⟨⟨Z894,(R (R Z5907 u24 24) u88 88),Z894,Z894⟩,⟨Z1833,(R (R (R Z7635 u24 24) u88 88) u92 92),Z1833,Z1833⟩,(R Z2757 u56 56),(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5220 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z6454 u24 24) u88 88),Z1167,Z1167⟩,(R u120 Z2072 120),Z3351⟩,⟨⟨Z308,(R (R Z5389 u63 63) u127 127),Z308,Z308⟩,⟨Z1424,(R (R Z6736 u24 24) u88 88),Z1424,Z1424⟩,(R u109 Z2319 109),Z3672⟩,⟨⟨(R Z537 u12 12),(R Z5653 u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1712,Z7311,Z1712,Z1712⟩,(R u49 Z2576 49),Z4190⟩,⟨⟨Z936,Z6020,Z936,Z936⟩,⟨Z1860,(R (R Z7661 u24 24) u88 88),Z1860,Z1860⟩,(R u120 Z2869 120),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,(R (R Z6188 u24 24) u88 88),Z993,Z993⟩,⟨(R Z1945 u46 46),(R Z7797 u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2964⟩,⟨⟨Z164,Z5268,Z164,Z164⟩,⟨(R u93 Z1299 93),(R Z6498 u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2171,Z3456⟩,⟨⟨Z357,(R (R Z5462 u96 96) u126 126),Z357,Z357⟩,⟨(R u93 Z1493 93),Z6850,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2457 u16 16) u46 46),Z3763⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5738 u96 96) u112 112),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u39 Z1772 39),(R (R Z7504 u24 24) u88 88),(R u39 Z1772 39),(R u39 Z1772 39)⟩,(R (R Z2650 u56 56) u60 60),Z4314⟩⟩,⟨⟨⟨Z35,(R Z4850 u96 96),Z35,Z35⟩,⟨(R Z1039 u92 92),(R Z6250 u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1971,(R Z3051 u127 127)⟩,⟨⟨(R u1 Z200 1),Z5318,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1352,Z6560,Z1352,Z1352⟩,Z2209,Z3531⟩,⟨⟨(R Z402 u88 88),(R Z5527 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1509 29),(R (R Z7056 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2514 113),Z3823⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z5788 u63 63) u126 126) u127 127),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1821,(R (R Z7570 u24 24) u88 88),Z1821,Z1821⟩,(R u120 Z2673 120),Z4388⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4903 u63 63) u126 126) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R (R Z6402 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2030,Z3320⟩,⟨⟨Z277,(R Z5358 u112 112),Z277,Z277⟩,⟨Z1383,(R Z6630 u108 108),Z1383,Z1383⟩,Z2253,Z3619⟩,⟨⟨Z495,(R (R (R Z5607 u63 63) u96 96) u127 127),Z495,Z495⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7138 u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z3986⟩,⟨⟨Z921,Z5976,Z921,Z921⟩,⟨Z1837,(R (R (R Z7639 u24 24) u88 88) u92 92),Z1837,Z1837⟩,(R u120 Z2772 120),(R (R Z4545 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5236 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1192,(R (R Z6462 u24 24) u88 88),Z1192,Z1192⟩,(R u45 Z2084 45),Z3359⟩,⟨⟨(R u39 Z315 39),(R Z5403 u112 112),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1469 29),Z6810,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2323 109),Z3684⟩,⟨⟨(R u76 Z543 76),(R (R (R Z5662 u63 63) u96 96) u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1735,(R (R (R Z7332 u24 24) u88 88) u92 92),Z1735,Z1735⟩,(R u49 Z2587 49),Z4254⟩,⟨⟨Z967,(R (R Z6054 u24 24) u88 88),Z967,Z967⟩,⟨Z1867,(R (R Z7680 u24 24) u88 88),Z1867,Z1867⟩,(R u128 (R u120 Z2877 120) 128),(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4814,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z6200,Z1003,Z1003⟩,⟨Z1954,(R Z7801 u108 108),Z1954,Z1954⟩,(R u124 Z2986 124)⟩,⟨⟨(R u76 Z172 76),Z5278,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1317,(R (R Z6508 u92 92) u108 108),Z1317,Z1317⟩,(R Z2183 u108 108),Z3463⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5472 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R (R Z6889 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2490 49),Z3773⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R (R Z5746 u63 63) u96 96) u112 112) u127 127),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1799,(R (R Z7508 u24 24) u88 88),Z1799,Z1799⟩,(R (R Z2654 u56 56) u60 60),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,(R Z6268 u108 108),Z1065,Z1065⟩,Z1975,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u65 Z233 65),(R (R Z5326 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1356 u92 92),(R Z6576 u108 108),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2230,Z3572⟩,⟨⟨(R u65 Z440 65),(R (R Z5550 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z7086,Z1553,Z1553⟩,(R u113 Z2519 113),Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5810 u63 63) u112 112) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,(R (R Z7575 u24 24) u88 88),Z1825,Z1825⟩,(R u49 Z2688 49),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5202,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z6412,Z1140,Z1140⟩,(R u39 Z2035 39),Z3325⟩,⟨⟨Z289,Z5373,Z289,Z289⟩,⟨(R Z1408 u92 92),(R Z6644 u108 108),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R (R Z2268 u12 12) u60 60),Z3637⟩,⟨⟨(R Z510 u78 78),(R (R Z5616 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7203 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2553 113),Z4002⟩,⟨⟨Z926,(R Z5988 u92 92),Z926,Z926⟩,⟨Z1845,(R (R Z7644 u24 24) u88 88),Z1845,Z1845⟩,(R Z2785 u126 126),Z4556⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5246 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),(R (R Z6470 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2121 109),Z3395⟩,⟨⟨Z329,(R (R (R Z5417 u63 63) u126 126) u127 127),Z329,Z329⟩,⟨(R u29 Z1474 29),(R (R Z6820 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2328 109),Z3729⟩,⟨⟨(R u76 Z547 76),(R (R Z5679 u63 63) u127 127),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1751,(R (R (R Z7336 u24 24) u88 88) u108 108),Z1751,Z1751⟩,(R u49 Z2591 49),(R Z4270 u96 96)⟩,⟨⟨Z971,(R Z6076 u108 108),Z971,Z971⟩,⟨Z1871,(R (R Z7705 u92 92) u108 108),Z1871,Z1871⟩,(R u120 (R Z2889 u88 88) 120),(R (R (R Z4707 u63 63) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1010 u24 24),Z6216,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1961,Z2999⟩,⟨⟨(R u76 Z181 76),(R Z5296 u126 126),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1327,Z6534,Z1327,Z1327⟩,Z2187,Z3495⟩,⟨⟨(R u80 Z381 80),(R (R Z5480 u63 63) u127 127),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1501 29),(R (R Z6974 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2506 113),Z3797⟩,⟨⟨Z724,(R Z5759 u126 126),Z724,Z724⟩,⟨(R Z1812 u103 103),(R (R Z7515 u92 92) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u124 Z2662 124),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4867 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z6354 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u39 Z1984 39),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u14 Z258 14),(R Z5338 u126 126),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1360,Z6592,Z1360,Z1360⟩,(R Z2236 u108 108),Z3589⟩,⟨⟨(R u14 Z465 14),(R (R Z5576 u63 63) u127 127),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1565 29),Z7093,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2524 49),Z3875⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5852 u63 63) u126 126) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,(R Z7605 u108 108),Z1829,Z1829⟩,(R u113 Z2719 113),Z4474⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5209,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R Z6424 u108 108),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2045,Z3335⟩,⟨⟨(R Z297 u78 78),(R (R Z5381 u63 63) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1412,Z6664,Z1412,Z1412⟩,(R u109 Z2315 109),Z3644⟩,⟨⟨Z532,(R (R Z5637 u63 63) u127 127),Z532,Z532⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2557 113),Z4024⟩,⟨⟨Z931,(R Z6004 u108 108),Z931,Z931⟩,⟨Z1851,(R (R Z7652 u24 24) u88 88),Z1851,Z1851⟩,(R u120 Z2820 120),(R Z4602 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5257 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R (R Z6478 u24 24) u88 88),Z1254,Z1254⟩,Z2136,Z3422⟩,⟨⟨Z343,Z5433,Z343,Z343⟩,⟨(R u93 Z1485 93),(R (R Z6826 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2383 45),Z3735⟩,⟨⟨Z555,(R Z5708 u96 96),Z555,Z555⟩,⟨Z1756,(R (R Z7340 u24 24) u88 88),Z1756,Z1756⟩,(R u113 Z2612 113),Z4280⟩,⟨⟨Z983,(R (R Z6122 u24 24) u88 88),Z983,Z983⟩,⟨(R u109 Z1905 109),Z7742,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2928 113),(R Z4773 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4790,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z6182,Z989,Z989⟩,⟨Z1937,Z7770,Z1937,Z1937⟩,Z2952⟩,⟨⟨Z148,(R (R Z5263 u96 96) u112 112),Z148,Z148⟩,⟨(R u93 Z1287 93),(R (R Z6488 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2152,Z3452⟩,⟨⟨(R Z352 u103 103),(R (R Z5442 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1490 93),Z6842,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3759⟩,⟨⟨(R u76 Z593 76),(R (R Z5723 u96 96) u126 126),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1763,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1763,Z1763⟩,(R u113 Z2617 113),(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4843,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z6244,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z1967,(R u124 Z3034 124)⟩,⟨⟨(R u76 Z187 76),(R (R (R Z5312 u63 63) u126 126) u127 127),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1343,Z6546,Z1343,Z1343⟩,Z2197,Z3506⟩,⟨⟨Z392,(R Z5516 u112 112),Z392,Z392⟩,⟨(R u29 (R u14 Z1506 14) 29),Z7039,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2511 113),Z3813⟩,⟨⟨(R u80 Z758 80),(R Z5777 u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1818,(R (R (R Z7567 u24 24) u88 88) u92 92),Z1818,Z1818⟩,(R u124 Z2669 124),Z4372⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4888 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),(R Z6376 u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u39 Z1998 39),Z3317⟩,⟨⟨(R u14 Z267 14),Z5345,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1380,Z6612,Z1380,Z1380⟩,Z2243,Z3616⟩,⟨⟨(R Z483 u12 12),(R (R Z5597 u63 63) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7110 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2529 49),Z3881⟩,⟨⟨Z906,Z5956,Z906,Z906⟩,⟨Z1834,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z1834,Z1834⟩,(R u120 Z2763 120),(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5221 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,(R (R Z6456 u24 24) u88 88),Z1186,Z1186⟩,(R u120 Z2075 120),Z3352⟩,⟨⟨(R u39 Z309 39),Z5397,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z6794 u24 24) u88 88),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u109 Z2320 109),Z3675⟩,⟨⟨(R u76 Z539 76),(R Z5654 u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1723,(R Z7313 u108 108),Z1723,Z1723⟩,(R u49 Z2577 49),Z4194⟩,⟨⟨Z941,Z6024,Z941,Z941⟩,⟨Z1863,(R (R (R Z7667 u24 24) u88 88) u108 108),Z1863,Z1863⟩,(R u128 (R u120 Z2871 120) 128),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,(R Z6190 u92 92),Z997,Z997⟩,⟨(R Z1946 u46 46),(R Z7798 u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2965⟩,⟨⟨(R Z165 u12 12),Z5271,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1304,(R Z6500 u92 92),Z1304,Z1304⟩,Z2179,Z3458⟩,⟨⟨Z360,(R (R (R Z5463 u63 63) u96 96) u127 127),Z360,Z360⟩,⟨(R u93 Z1494 93),(R Z6856 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3764⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5741 u96 96) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u39 Z1782 39),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R Z2651 u56 56),Z4316⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4852 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z6252 u92 92),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,Z1972,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u65 Z221 65),Z5320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z6564,Z1353,Z1353⟩,Z2210,Z3533⟩,⟨⟨Z406,(R (R Z5531 u63 63) u127 127),Z406,Z406⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7083 u24 24) u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2516 113),Z3830⟩,⟨⟨(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R Z5800 u126 126),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112)⟩,⟨Z1822,(R (R (R Z7571 u24 24) u88 88) u108 108),Z1822,Z1822⟩,(R u124 Z2674 124),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),(R (R Z6404 u24 24) u88 88),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u39 Z2031 39),Z3321⟩,⟨⟨Z283,(R Z5361 u126 126),Z283,Z283⟩,⟨Z1401,(R Z6632 u108 108),Z1401,Z1401⟩,(R Z2263 u60 60),Z3620⟩,⟨⟨(R u76 Z499 76),Z5608,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7154 u108 108),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113),Z3996⟩,⟨⟨Z922,Z5980,Z922,Z922⟩,⟨Z1838,(R (R (R Z7640 u24 24) u88 88) u92 92),Z1838,Z1838⟩,(R u120 Z2773 120),(R (R Z4546 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5237,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R (R Z6464 u24 24) u88 88),Z1193,Z1193⟩,(R u109 Z2110 109),Z3372⟩,⟨⟨Z317,(R (R Z5407 u63 63) u127 127),Z317,Z317⟩,⟨(R u29 Z1470 29),(R Z6811 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2324 109),Z3716⟩,⟨⟨(R u76 Z544 76),Z5663,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1736,(R (R Z7333 u24 24) u88 88),Z1736,Z1736⟩,(R u49 Z2588 49),Z4258⟩,⟨⟨Z968,(R (R Z6056 u24 24) u88 88),Z968,Z968⟩,⟨(R Z1868 u108 108),(R Z7689 u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 Z2878 120),(R (R Z4672 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z6204,Z1004,Z1004⟩,Z1956,(R u124 Z2987 124)⟩,⟨⟨(R u76 Z175 76),Z5279,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1321,(R Z6512 u92 92),Z1321,Z1321⟩,(R Z2184 u108 108),Z3464⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5474,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1498 93),(R (R Z6947 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2494 49),Z3774⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R (R Z5752 u63 63) u96 96) u126 126) u127 127),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1800,(R (R Z7509 u24 24) u88 88),Z1800,Z1800⟩,(R u124 (R u120 Z2659 120) 124),Z4330⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z6272,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1976,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z244,Z5327,Z244,Z244⟩,⟨(R Z1357 u92 92),Z6578,(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2232,Z3575⟩,⟨⟨(R u65 Z447 65),(R Z5554 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1554 29),(R Z7088 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2521 113),Z3868⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,(R (R Z7576 u24 24) u88 88),Z1826,Z1826⟩,(R u113 Z2708 113),(R (R Z4465 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5203 u112 112),Z87,Z87⟩,⟨(R Z1142 u88 88),Z6414,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u39 Z2037 39),Z3327⟩,⟨⟨Z292,Z5375,Z292,Z292⟩,⟨(R Z1409 u92 92),(R Z6648 u108 108),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R (R u45 (R Z2312 u13 13) 45) u46 46),Z3639⟩,⟨⟨Z512,(R Z5620 u112 112),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7204 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2554 113),(R Z4006 u96 96)⟩,⟨⟨Z927,Z5992,Z927,Z927⟩,⟨Z1847,(R (R (R Z7645 u24 24) u88 88) u108 108),Z1847,Z1847⟩,Z2787,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5248,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),(R (R Z6472 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2122 109),Z3399⟩,⟨⟨Z332,(R Z5429 u126 126),Z332,Z332⟩,⟨(R u29 Z1477 29),(R (R Z6821 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2360 109),Z3730⟩,⟨⟨(R u76 Z548 76),(R (R Z5692 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1752,(R (R Z7337 u24 24) u88 88),Z1752,Z1752⟩,(R u113 Z2602 113),Z4274⟩,⟨⟨Z979,Z6080,Z979,Z979⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7706 u92 92),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2895 49),(R (R (R Z4708 u63 63) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4837 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z6220,Z1018,Z1018⟩,Z1962,Z3019⟩,⟨⟨(R u76 Z182 76),(R (R Z5297 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1328,Z6536,Z1328,Z1328⟩,(R Z2188 u108 108),Z3496⟩,⟨⟨(R u80 Z384 80),(R (R Z5493 u63 63) u127 127),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2507 113),Z3799⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5760 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1813 u103 103),(R Z7516 u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u124 Z2663 124),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4869,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z6356 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u39 Z1987 39),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u14 Z261 14),(R (R Z5339 u63 63) u127 127),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1363,Z6596,Z1363,Z1363⟩,(R Z2237 u108 108),Z3591⟩,⟨⟨(R u14 Z466 14),(R (R (R Z5580 u63 63) u112 112) u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1567 29),(R (R Z7095 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2525 49),Z3876⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5856 u63 63) u112 112) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,Z7606,Z1830,Z1830⟩,Z2731,Z4490⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5211 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,Z6428,Z1146,Z1146⟩,Z2048,Z3337⟩,⟨⟨(R Z298 u78 78),Z5383,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1414,Z6680,Z1414,Z1414⟩,(R u109 Z2316 109),Z3647⟩,⟨⟨(R Z533 u12 12),(R (R Z5642 u63 63) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7265 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2558 113),(R Z4032 u112 112)⟩,⟨⟨Z932,Z6008,Z932,Z932⟩,⟨Z1854,(R (R (R Z7653 u24 24) u88 88) u108 108),Z1854,Z1854⟩,(R (R Z2839 u103 103) u127 127),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5258 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R Z6480 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2145,Z3427⟩,⟨⟨(R Z348 u103 103),Z5434,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z6832 u92 92) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3738⟩,⟨⟨Z557,(R (R Z5715 u96 96) u126 126),Z557,Z557⟩,⟨Z1759,(R (R Z7341 u24 24) u88 88),Z1759,Z1759⟩,(R u113 Z2613 113),Z4286⟩,⟨⟨Z984,(R (R Z6124 u24 24) u88 88),Z984,Z984⟩,⟨(R u109 Z1906 109),(R Z7748 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2933 113),Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4792,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,Z6184,Z991,Z991⟩,⟨Z1940,(R Z7776 u108 108),Z1940,Z1940⟩,Z2953⟩,⟨⟨Z160,(R (R Z5266 u96 96) u126 126),Z160,Z160⟩,⟨(R u93 Z1292 93),(R Z6494 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2156,Z3454⟩,⟨⟨Z353,(R Z5452 u126 126),Z353,Z353⟩,⟨(R u93 Z1491 93),Z6848,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2421 109),Z3761⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1765,(R (R Z7502 u24 24) u88 88),Z1765,Z1765⟩,Z2628,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4848 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z6246 u24 24) u88 88),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,Z1968,(R u124 Z3035 124)⟩,⟨⟨Z190,Z5314,Z190,Z190⟩,⟨Z1350,Z6548,Z1350,Z1350⟩,Z2198,Z3512⟩,⟨⟨(R u80 Z394 80),(R (R Z5520 u63 63) u127 127),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1507 29),(R (R Z7041 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2512 113),Z3816⟩,⟨⟨(R u80 Z759 80),(R (R Z5778 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1819,(R (R Z7568 u24 24) u88 88),Z1819,Z1819⟩,(R u124 (R u120 Z2671 120) 124),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4893 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),Z6392,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u39 Z1999 39),Z3318⟩,⟨⟨Z270,Z5346,Z270,Z270⟩,⟨Z1381,Z6620,Z1381,Z1381⟩,Z2244,Z3617⟩,⟨⟨(R u76 Z488 76),(R (R Z5603 u96 96) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z7111 u24 24) u88 88) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2530 49),Z3915⟩,⟨⟨Z907,Z5964,Z907,Z907⟩,⟨Z1835,(R (R (R Z7637 u24 24) u88 88) u92 92),Z1835,Z1835⟩,(R u120 Z2764 120),(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5233 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,(R (R Z6458 u24 24) u88 88),Z1187,Z1187⟩,(R (R Z2078 u103 103) u112 112),Z3355⟩,⟨⟨(R u39 Z310 39),(R Z5398 u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z6799 u108 108),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,(R u109 Z2321 109),Z3677⟩,⟨⟨(R u76 Z541 76),(R Z5656 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1733,Z7318,Z1733,Z1733⟩,(R u49 Z2578 49),Z4228⟩,⟨⟨Z959,Z6036,Z959,Z959⟩,⟨(R Z1865 u108 108),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u120 Z2872 120),(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4811 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R Z6192 u92 92),Z998,Z998⟩,⟨(R Z1948 u46 46),(R Z7799 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z166 u12 12),(R Z5275 u126 126),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1307,(R Z6502 u92 92),Z1307,Z1307⟩,Z2180,Z3460⟩,⟨⟨Z366,Z5464,Z366,Z366⟩,⟨(R u93 Z1495 93),Z6857,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3765⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5742 u63 63) u96 96) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1783 39),(R (R Z7506 u24 24) u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R Z2652 u60 60),Z4318⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4857 u96 96) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z6256,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,Z1973,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z227 65),(R Z5322 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1354 u92 92),Z6572,(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2211,Z3559⟩,⟨⟨(R u1 Z408 1),(R (R Z5537 u96 96) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),(R Z7084 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2517 113),Z3854⟩,⟨⟨Z830,(R (R Z5801 u63 63) u127 127),Z830,Z830⟩,⟨Z1823,(R (R Z7572 u24 24) u88 88),Z1823,Z1823⟩,(R u49 Z2682 49),Z4422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5198,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,(R Z6406 u92 92),Z1138,Z1138⟩,(R u39 Z2032 39),Z3323⟩,⟨⟨Z285,(R (R Z5368 u96 96) u112 112),Z285,Z285⟩,⟨Z1406,(R Z6636 u108 108),Z1406,Z1406⟩,(R (R Z2266 u12 12) u60 60),Z3632⟩,⟨⟨(R u76 Z500 76),Z5610,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7174,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2551 113),Z3998⟩,⟨⟨Z923,(R (R Z5982 u24 24) u88 88),Z923,Z923⟩,⟨Z1840,(R (R (R Z7641 u24 24) u88 88) u92 92),Z1840,Z1840⟩,(R u120 Z2776 120),(R (R (R Z4549 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5238,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z6466 u24 24) u88 88) u108 108),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2115 109),Z3378⟩,⟨⟨(R u39 Z318 39),(R (R Z5410 u112 112) u126 126),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1472 29),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2325 109),Z3725⟩,⟨⟨(R u76 Z545 76),(R (R Z5671 u63 63) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1749,(R (R Z7334 u24 24) u88 88),Z1749,Z1749⟩,(R u49 Z2589 49),Z4262⟩,⟨⟨Z969,(R Z6058 u92 92),Z969,Z969⟩,⟨(R Z1869 u108 108),(R (R Z7690 u92 92) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u128 (R u120 Z2880 120) 128),(R (R (R Z4705 u63 63) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4825 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R Z6208 u108 108),Z1005,Z1005⟩,Z1957,(R u124 Z2988 124)⟩,⟨⟨(R u76 Z176 76),(R Z5283 u126 126),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1322,(R Z6524 u92 92),Z1322,Z1322⟩,(R Z2185 u108 108),Z3488⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5475,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1499 93),(R (R Z6959 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2501 49),Z3793⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5754,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1801,(R (R Z7510 u24 24) u88 88),Z1801,Z1801⟩,(R u120 Z2660 120),Z4334⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z6284,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z1981 39),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z247,Z5333,Z247,Z247⟩,⟨Z1358,Z6580,Z1358,Z1358⟩,Z2233,Z3581⟩,⟨⟨Z455,(R (R Z5558 u63 63) u127 127),Z455,Z455⟩,⟨(R u29 Z1555 29),Z7089,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2522,Z3873⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5841 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,(R Z7580 u92 92),Z1827,Z1827⟩,(R u113 Z2713 113),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5207 u63 63) u127 127),Z88,Z88⟩,⟨(R Z1143 u88 88),Z6416,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u39 Z2039 39),Z3328⟩,⟨⟨(R Z294 u78 78),Z5376,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1410 u92 92),Z6656,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2313 109),Z3641⟩,⟨⟨Z525,(R Z5623 u126 126),Z525,Z525⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7215 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z4009⟩,⟨⟨Z928,Z5996,Z928,Z928⟩,⟨Z1848,(R (R Z7646 u24 24) u88 88),Z1848,Z1848⟩,(R u39 Z2806 39),Z4596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5249,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R (R Z6474 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2128 109),Z3413⟩,⟨⟨Z334,(R (R Z5430 u63 63) u127 127),Z334,Z334⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3732⟩,⟨⟨Z550,(R (R (R Z5701 u63 63) u112 112) u127 127),Z550,Z550⟩,⟨Z1753,(R (R Z7338 u24 24) u88 88),Z1753,Z1753⟩,(R u113 Z2604 113),Z4276⟩,⟨⟨Z980,Z6092,Z980,Z980⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z7734 u108 108),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u113 Z2921 113),(R (R (R Z4731 u63 63) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z6224,Z1019,Z1019⟩,Z1963,(R u124 Z3028 124)⟩,⟨⟨(R u76 Z184 76),(R Z5301 u126 126),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1330,Z6540,Z1330,Z1330⟩,Z2189,Z3498⟩,⟨⟨Z386,(R (R Z5498 u63 63) u127 127),Z386,Z386⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6994 u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2508 113),Z3800⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5768,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1814 u103 103),(R Z7532 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u124 (R u120 Z2665 120) 124),(R Z4362 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4874 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z6360 u92 92),Z1095,Z1095⟩,(R u39 Z1989 39),(R Z3180 u64 64)⟩,⟨⟨(R u14 Z262 14),Z5340,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1368,(R Z6604 u108 108),Z1368,Z1368⟩,(R Z2238 u108 108),Z3613⟩,⟨⟨(R u14 Z476 14),(R (R (R Z5586 u63 63) u126 126) u127 127),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1590 93),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2526 49),Z3877⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5862 u63 63) u126 126) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R (R (R Z7633 u24 24) u88 88) u92 92),Z1831,Z1831⟩,Z2734,Z4492⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5215,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u120 Z2068 120),Z3339⟩,⟨⟨(R Z299 u78 78),(R Z5385 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1415,Z6692,Z1415,Z1415⟩,(R u109 Z2317 109),Z3649⟩,⟨⟨(R Z535 u12 12),(R (R (R Z5646 u63 63) u112 112) u127 127),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7308 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2574,(R Z4042 u126 126)⟩,⟨⟨Z933,Z6012,Z933,Z933⟩,⟨Z1856,(R (R Z7654 u24 24) u88 88),Z1856,Z1856⟩,(R u120 Z2867 120),(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,(R Z5259 u96 96),Z139,Z139⟩,⟨Z1278,(R (R Z6482 u24 24) u88 88),Z1278,Z1278⟩,Z2146,Z3428⟩,⟨⟨(R Z349 u103 103),Z5436,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1487 93),Z6839,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2386 45),Z3739⟩,⟨⟨Z558,(R (R (R Z5716 u63 63) u96 96) u127 127),Z558,Z558⟩,⟨Z1760,(R Z7370 u108 108),Z1760,Z1760⟩,(R u113 Z2614 113),Z4288⟩,⟨⟨Z985,(R Z6126 u92 92),Z985,Z985⟩,⟨(R Z1920 u103 103),(R Z7749 u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2934 113),(R Z4782 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4798 u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,(R (R Z6186 u24 24) u88 88),Z992,Z992⟩,⟨Z1943,(R Z7778 u108 108),Z1943,Z1943⟩,Z2963⟩,⟨⟨(R Z163 u12 12),(R (R (R Z5267 u63 63) u96 96) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1293 93),(R Z6496 u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2170,Z3455⟩,⟨⟨Z354,(R (R Z5459 u96 96) u112 112),Z354,Z354⟩,⟨(R u93 Z1492 93),(R Z6849 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3762⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z5737 u63 63) u96 96) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u39 Z1770 39),(R (R Z7503 u24 24) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2649 u56 56) u60 60),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4849 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(R (R Z6248 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1969,Z3041⟩,⟨⟨(R u1 Z195 1),(R Z5316 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1351,Z6556,Z1351,Z1351⟩,Z2199,Z3525⟩,⟨⟨(R u80 Z397 80),Z5526,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7054,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2513 113),Z3817⟩,⟨⟨Z776,(R (R (R Z5782 u63 63) u112 112) u127 127),Z776,Z776⟩,⟨Z1820,(R (R Z7569 u24 24) u88 88),Z1820,Z1820⟩,(R u124 (R u120 Z2672 120) 124),Z4382⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4897 u63 63) u112 112) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),Z6396,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u39 Z2002 39),Z3319⟩,⟨⟨Z276,(R Z5347 u112 112),Z276,Z276⟩,⟨Z1382,Z6624,Z1382,Z1382⟩,Z2247,Z3618⟩,⟨⟨(R u76 Z489 76),(R (R Z5606 u96 96) u126 126),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7112 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3922⟩,⟨⟨Z920,Z5968,Z920,Z920⟩,⟨Z1836,(R (R (R Z7638 u24 24) u88 88) u92 92),Z1836,Z1836⟩,Z2770,(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5234 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1191,(R (R Z6460 u24 24) u88 88),Z1191,Z1191⟩,Z2083,Z3357⟩,⟨⟨Z314,(R (R Z5402 u63 63) u127 127),Z314,Z314⟩,⟨(R u29 Z1468 29),(R (R Z6806 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2322 109),Z3680⟩,⟨⟨(R u76 Z542 76),(R (R Z5658 u96 96) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1734,(R (R Z7320 u24 24) u88 88),Z1734,Z1734⟩,(R u49 Z2579 49),(R Z4236 u112 112)⟩,⟨⟨Z960,Z6046,Z960,Z960⟩,⟨(R Z1866 u108 108),(R (R Z7674 u24 24) u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u128 (R u120 Z2874 120) 128),(R (R Z4669 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4812 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z6196,Z999,Z999⟩,⟨Z1951,(R Z7800 u108 108),Z1951,Z1951⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z167 u12 12),(R (R Z5276 u63 63) u127 127),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1309,(R (R Z6506 u92 92) u108 108),Z1309,Z1309⟩,Z2182,Z3462⟩,⟨⟨(R Z375 u16 16),Z5466,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1496 93),(R Z6863 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3769⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5745 u96 96) u112 112) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1789,(R (R Z7507 u24 24) u88 88),Z1789,Z1789⟩,(R (R Z2653 u56 56) u60 60),Z4322⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4858 u63 63) u96 96) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z6260,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1974,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u65 Z232 65),(R Z5325 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1355 u92 92),(R Z6574 u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2229,Z3566⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z7085,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,(R u113 Z2518 113),Z3861⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5805 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,(R (R Z7574 u24 24) u88 88),Z1824,Z1824⟩,(R u49 Z2687 49),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5199,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,Z6410,Z1139,Z1139⟩,(R u39 Z2034 39),Z3324⟩,⟨⟨Z286,(R (R (R Z5372 u63 63) u96 96) u127 127),Z286,Z286⟩,⟨(R Z1407 u92 92),(R Z6640 u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R (R Z2267 u12 12) u60 60),Z3633⟩,⟨⟨(R u76 Z501 76),Z5611,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1659,(R (R Z7176 u24 24) u88 88),Z1659,Z1659⟩,(R u113 Z2552 113),Z4000⟩,⟨⟨Z924,(R (R Z5984 u24 24) u88 88),Z924,Z924⟩,⟨Z1843,(R (R Z7643 u24 24) u88 88),Z1843,Z1843⟩,Z2779,(R (R (R Z4552 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5245 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z6468 u24 24) u88 88) u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2116 109),Z3393⟩,⟨⟨(R u39 Z320 39),(R (R (R Z5411 u63 63) u112 112) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1473 29),(R (R Z6819 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2326 109),Z3726⟩,⟨⟨(R u76 Z546 76),Z5673,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1750,(R (R Z7335 u24 24) u88 88),Z1750,Z1750⟩,(R u49 Z2590 49),Z4266⟩,⟨⟨Z970,(R Z6074 u108 108),Z970,Z970⟩,⟨(R Z1870 u108 108),(R Z7697 u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u128 (R u120 Z2883 120) 128),(R (R (R Z4706 u63 63) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4827 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,Z6212,Z1009,Z1009⟩,Z1960,(R Z2997 u126 126)⟩,⟨⟨(R u76 Z178 76),(R (R Z5284 u63 63) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1323,(R Z6528 u92 92),Z1323,Z1323⟩,(R Z2186 u108 108),Z3489⟩,⟨⟨Z380,(R Z5479 u126 126),Z380,Z380⟩,⟨Z1500,(R (R (R Z6971 u24 24) u88 88) u92 92),Z1500,Z1500⟩,(R u49 Z2505 49),Z3794⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z5756 u112 112),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1811,(R Z7512 u92 92),Z1811,Z1811⟩,(R u120 Z2661 120),Z4336⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4866 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z6350,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z1983 39),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u14 Z249 14),(R Z5335 u112 112),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1359 u92 92),Z6588,(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2235,Z3587⟩,⟨⟨Z459,(R (R Z5571 u63 63) u127 127),Z459,Z459⟩,⟨(R u29 Z1556 29),Z7091,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2523 49),Z3874⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,(R (R Z7581 u92 92) u108 108),Z1828,Z1828⟩,(R u113 Z2714 113),(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5208,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R Z6422 u108 108),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2041,Z3331⟩,⟨⟨(R Z295 u78 78),(R Z5380 u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1411 u92 92),Z6660,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2314 109),Z3642⟩,⟨⟨Z531,(R (R Z5624 u63 63) u127 127),Z531,Z531⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7229 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2556 113),Z4016⟩,⟨⟨Z930,Z6000,Z930,Z930⟩,⟨Z1850,(R (R Z7650 u24 24) u88 88),Z1850,Z1850⟩,(R u120 Z2817 120),Z4597⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5252,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R (R Z6476 u24 24) u88 88),Z1200,Z1200⟩,Z2133,Z3417⟩,⟨⟨Z340,(R Z5432 u96 96),Z340,Z340⟩,⟨(R u93 Z1484 93),(R (R Z6823 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2382,Z3733⟩,⟨⟨Z551,(R (R (R Z5707 u63 63) u126 126) u127 127),Z551,Z551⟩,⟨Z1755,(R (R Z7339 u24 24) u88 88),Z1755,Z1755⟩,(R u113 Z2605 113),Z4278⟩,⟨⟨Z981,Z6118,Z981,Z981⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7741 u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u113 Z2927 113),(R (R (R Z4732 u63 63) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z6228,Z1025,Z1025⟩,Z1965,(R u124 Z3029 124)⟩,⟨⟨(R u76 Z185 76),(R (R Z5302 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1341,(R Z6542 u108 108),Z1341,Z1341⟩,Z2193,Z3503⟩,⟨⟨(R u80 Z388 80),(R (R (R Z5502 u63 63) u112 112) u127 127),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1504 29),(R Z7009 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2509 113),Z3810⟩,⟨⟨(R u80 Z755 80),(R Z5772 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1815,Z7537,Z1815,Z1815⟩,(R u120 Z2666 120),(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4875 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z6366,Z1105,Z1105⟩,(R u39 Z1990 39),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z263,Z5342,Z263,Z263⟩,⟨Z1369,Z6608,Z1369,Z1369⟩,(R Z2239 u108 108),Z3614⟩,⟨⟨(R u14 Z477 14),Z5592,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1591 93),(R (R Z7108 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2527 49),Z3878⟩,⟨⟨Z883,(R (R (R (R Z5868 u63 63) u112 112) u126 126) u127 127),Z883,Z883⟩,⟨Z1832,(R (R (R Z7634 u24 24) u88 88) u92 92),Z1832,Z1832⟩,Z2754,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5216,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R (R (R Z6452 u24 24) u88 88) u92 92),Z1148,Z1148⟩,Z2069,Z3341⟩,⟨⟨Z300,(R Z5388 u126 126),Z300,Z300⟩,⟨Z1418,(R (R Z6719 u24 24) u88 88),Z1418,Z1418⟩,(R u109 Z2318 109),Z3656⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5652 u63 63) u126 126) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2575,(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z934,Z6016,Z934,Z934⟩,⟨Z1857,(R (R (R Z7660 u24 24) u88 88) u108 108),Z1857,Z1857⟩,(R u128 (R u120 Z2868 120) 128),(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5261 u96 96),Z141,Z141⟩,⟨(R u93 Z1281 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2150,Z3430⟩,⟨⟨(R Z350 u103 103),(R Z5438 u112 112),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1488 93),Z6840,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3756⟩,⟨⟨Z564,(R Z5719 u96 96),Z564,Z564⟩,⟨Z1761,(R (R Z7489 u24 24) u88 88),Z1761,Z1761⟩,(R u113 Z2615 113),Z4290⟩,⟨⟨Z986,Z6148,Z986,Z986⟩,⟨Z1924,(R Z7750 u108 108),Z1924,Z1924⟩,Z2942,(R (R Z4783 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21546 ok21546)
