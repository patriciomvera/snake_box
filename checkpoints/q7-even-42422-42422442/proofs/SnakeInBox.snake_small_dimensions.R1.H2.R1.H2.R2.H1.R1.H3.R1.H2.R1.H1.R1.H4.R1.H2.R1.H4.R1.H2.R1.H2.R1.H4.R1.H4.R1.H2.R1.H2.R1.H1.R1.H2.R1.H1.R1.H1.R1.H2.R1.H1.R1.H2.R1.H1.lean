import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s33070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 140747018207246) (lf 57349)) (node (lf 1044936279962468516) (lf 9298023783451228373008) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125357547602052) (lf 8264925065921484406828) (lf 125357547602052) (lf 125357547602052)) (node (lf 6778560549) (lf 16846258284) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 8707755005684329529380) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 7084333434206809341976) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028197523471) (lf 864786793483468846) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 1130533262801600592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615582834835) (lf 13087703092) (lf 7969876246530466807864) (lf 100615582834835)) (node (lf 135802102669479) (lf 774706002561171486) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 8265006136212335362102) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986896951) (lf 10066722838) (lf 7986896951) (lf 7986896951))) (node (node (lf 6510092319) (lf 684626313834856464) (lf 8781695132953935151192) (lf 6510092319)) (node (lf 2056383) (lf 138549069316126) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1008923970718318664) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 17181474884) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 1153052356020912142) (lf 2483200005)) (node (lf 26941055082509) (lf 1008885487811280912) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 100067101294636) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 82471626866710) (lf 7047274535) (lf 7047274535))) (node (node (lf 783705509597364358) (lf 89619861930000) (lf 7969885243834116915238) (lf 783705509597364358)) (node (lf 7717969971) (lf 8264961083723387158552) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418185) (lf 1008901980485746734) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040935654) (lf 1130534364192292972) (lf 16040935654) (lf 16040935654))) (node (node (lf 7895918115861830975622) (lf 138546787188803) (lf 9076843020541638803512) (lf 7895918115861830975622)) (node (lf 4362543159) (lf 7084360459103108497438) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603593) (lf 1135007169977909302) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597337) (lf 108862657576996) (lf 7852597337) (lf 7852597337))) (node (node (lf 55528894308389) (lf 711647913478176784) (lf 1153056760107286632) (lf 55528894308389)) (node (lf 12685058221) (lf 95668786282536) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 1135019264605585484) (lf 6510338135) (lf 6510338135)) (node (lf 3227943) (lf 127557845188696) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 7305739397988488773654) (lf 11208351879)) (node (lf 1062952877763674252) (lf 6346391613663047041048) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 11543314476) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1130538757541249062) (lf 1908841) (lf 1908841))) (node (node (lf 13959831692) (lf 774706001822973982) (lf 1062957271447273520) (lf 13959831692)) (node (lf 93091568025198314593337364) (lf 7896125281440327368728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 864790089333997620) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 129751768203276) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560988180) (lf 7516831811) (lf 8781695121958818873412) (lf 10330573028832560988180)) (node (lf 101717107974297) (lf 8265006123018195828766) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 112163071557696) (lf 53332287234073) (lf 53332287234073)) (node (lf 14020088513050675347516) (lf 130853024677926) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88858040197222780681601030) (lf 774698305577123856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 864783494948585512) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 138546787516494) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244337) (lf 135255903092846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 42334217674757) (lf 3342701) (lf 1153055655092715542) (lf 42334217674757)) (node (lf 855780147877691534) (lf 7527028270378879615000) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 9298167914032467279916) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 140754334187576) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147925139) (lf 918841537910636588) (lf 1062968266563715120) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 123155503644696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 112162266251316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679221) (lf 17181032462) (lf 7852679221) (lf 7852679221))) (node (node (lf 14765490316) (lf 15033172035) (lf 9076897071433748742214) (lf 14765490316)) (node (lf 499755) (lf 86868935426078) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 123158187999296) (lf 1007711) (lf 1007711)) (node (lf 17248813248) (lf 114361557975096) (lf 17248813248) (lf 17248813248))) (node (node (lf 1384489) (lf 810727102998806544) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 92366493614120) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 15033303136) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8707754992490189996044) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 7969885230639977381902) (lf 1106053)) (node (lf 3154485291) (lf 79170474934288) (lf 3154485291) (lf 3154485291)) (node (lf 43435608825863) (lf 810742495758942252) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638241445) (lf 2097403) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863553039) (lf 3219847) (lf 9003074047650059616292) (lf 43433863553039)) (node (lf 62126769446957) (lf 6715425574329711493144) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 1008901980485648430) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 1130538760359821392) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171548823) (lf 12214362166) (lf 1153030368606601272) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 774706004842872862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 1135007169977581622) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259798) (lf 114359276273686) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 6510092305) (lf 83572547584016) (lf 8781713147352444665944) (lf 6510092305)) (node (lf 1126004373065187498) (lf 7527046293573482151976) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321741) (lf 123152819290184) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 129755660517446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 8560027923010472411158) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 1008885487811330064) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852101) (lf 864785692092792876) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 1130494776941264932) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 79170072240144) (lf 9076897053841562697766) (lf 1187857)) (node (lf 12282388627) (lf 7527136356769936703512) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 963865985285799982) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040902830) (lf 1130538762373087342) (lf 16040902830) (lf 16040902830))) (node (node (lf 7896026205551422750854) (lf 112155421147203) (lf 1153055657374416952) (lf 7896026205551422750854)) (node (lf 35737953542185) (lf 8264952079822667284510) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288983) (lf 105558754000960) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 129753378816036) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 88255274414894044026257412) (lf 6420223621556246741008) (lf 1153056760912593012) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 8264952085320225423400) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 9298167931624653324364) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 135254426697816) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 1153022669743390742) (lf 13356032135)) (node (lf 61026184060967) (lf 711652308840333336) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710789) (lf 112161729380396) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161865) (lf 138004547862576) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013707411) (lf 86866653634590) (lf 972886377069330480) (lf 12013707411)) (node (lf 101716973740181) (lf 963853888912998424) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 8265006135112823734324) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 91268994875406) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119309428007061) (lf 1597518) (lf 8560226107782356140102) (lf 119309428007061)) (node (lf 106115288703145) (lf 1008893184392626206) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622509721) (lf 1135012667535769664) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224719085) (lf 13153894448) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100617059377319) (lf 774698308261478416) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362543153) (lf 1008898681950765096) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942040) (lf 123152819290196) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473717) (lf 17181884534) (lf 3473717) (lf 3473717)))) (node (node (node (lf 112709673787531) (lf 3375473) (lf 891802890870849572) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 756688307798474776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 138550008840236) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1130522266879852612) (lf 1941613) (lf 1941613))) (node (node (lf 12147925125) (lf 107213927350316) (lf 1071984262045827120) (lf 12147925125)) (node (lf 65424767508519) (lf 6346436652957855711262) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1135006070466052148) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 9932505108) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572064459407374) (lf 16912449603) (lf 9076770976141740277840) (lf 86441664369572064459407374)) (node (lf 516139) (lf 1008893184392724510) (lf 516139) (lf 516139)) (node (lf 1007691) (lf 112155421147208) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 130854232637496) (lf 3293443) (lf 3293443))) (node (node (lf 31339370061863) (lf 9297969740255699828752) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 963862686750916648) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 16845488142) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 7674521152677973508110) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 9076734911060837531662) (lf 1138823)) (node (lf 15772000427) (lf 1134986279256653840) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 810742498443296812) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 137998239137806) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387275) (lf 3441021) (lf 828753594659766310) (lf 96216999387275)) (node (lf 62125695639569) (lf 810731501447970840) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523155985) (lf 7896125293534955274286) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413527748780) (lf 1130537661385048152) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615985488019) (lf 105558753960000) (lf 9076734934150581715000) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 7527055295275178770462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 112162400469046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805122822326) (lf 130851950936086) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 417827) (lf 6641539514444890226704) (lf 1153055659521900632) (lf 417827)) (node (lf 8389140541) (lf 9297933724652820332584) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 917576) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 17181491270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 828744798566744086) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 117657408552976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99135754527527676485877828) (lf 9298023798844391161900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1130538757407031332) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288473613) (lf 1134986279256612880) (lf 1044936275599491120) (lf 3288473613)) (node (lf 31339638579237) (lf 864774698855563288) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192721) (lf 9298167915131978907694) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 91268860657676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48929945346069) (lf 1008918473160097859) (lf 8707755023276515573828) (lf 48929945346069)) (node (lf 3825639465) (lf 7084369466302363254814) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 1135012667535720512) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338057388088) (lf 11140464678) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 99517413499013) (lf 756683907872915472) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 819747495990444072) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 7516880974) (lf 14967038111) (lf 14967038111)) (node (lf 3522861) (lf 134155988795496) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476770955) (lf 3162467) (lf 8781541974282720559126) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 7895918115857467949080) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 1008900880974118956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807456308923179341512744) (lf 17180876848) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 945853788350218387) (lf 1134993975838007326) (lf 140750776483888) (lf 945853788350218387)) (node (lf 101716973625493) (lf 1008889885857841176) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 98961684234292) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 108861181181966) (lf 16443662547) (lf 16443662547))) (node (node (lf 118759605084310) (lf 138551552344148) (lf 8707836089169320017990) (lf 118759605084310)) (node (lf 7084382990303170461848) (lf 7896125284738862252062) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 123159866687640) (lf 105560633147456) (lf 123159866687640) (lf 123159866687640)) (node (lf 9445872513900345000124) (lf 15570108464) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127004935774343) (lf 783705504831881232) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624304824) (lf 8265060171711282511912) (lf 106115624304824) (lf 106115624304824)) (node (lf 843843) (lf 917588) (lf 843843) (lf 843843)) (node (lf 3408183) (lf 7969732107153134878732) (lf 3408183) (lf 3408183)))) (node (node (node (lf 95117487743109) (lf 3482023) (lf 1071946878650023972) (lf 95117487743109)) (node (lf 26941189365777) (lf 774702703623634968) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886822541) (lf 8264961095818015064110) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 1130538759554515012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836387863) (lf 864790088998453300) (lf 1071986461069115440) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 8264898036627138740254) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 9298167918430513791028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 114359142055956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 122058542669974) (lf 6346364587667236257808) (lf 9076843033735778336848) (lf 122058542669974)) (node (lf 1007659) (lf 8265105202209998159902) (lf 1007659) (lf 1007659)) (node (lf 1810643) (lf 13690830920) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 108864805060676) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128485) (lf 8264961079325340647440) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 123156577386536) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 16845684774) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 7969741115451901263886) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 8781695092272004923406) (lf 7158066364012550996100)) (node (lf 1417261) (lf 918813496337596432) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 7527091331768779194412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130522263658627092) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3383707) (lf 1107976775717486630) (lf 96217938911371)) (node (lf 1466419) (lf 98966247473176) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 963865983540903982) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 1130537662458789992) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171532423) (lf 13087801408) (lf 9076770962947600744504) (lf 118208171532423)) (node (lf 31339772813337) (lf 8264925058224903012382) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 8265105215404137693238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913337) (lf 91270471270436) (lf 7986913337) (lf 7986913337))) (node (node (lf 1466531) (lf 7526983229984559317008) (lf 1153051262549065832) (lf 1466531)) (node (lf 12953559221) (lf 783718698971414568) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 112157702864972) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 130855843250256) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 1044917583901753366) (lf 2617434119)) (node (lf 130303739076749) (lf 1134986279256981520) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 94563637723180) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1130531060959739942) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731948684) (lf 107212584845336) (lf 1107986671322202160) (lf 9731948684)) (node (lf 64325255864341) (lf 83570400493592) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027423888) (lf 138550143057966) (lf 14027423888) (lf 14027423888)) (node (lf 62129722695761) (lf 108861046964236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410069) (lf 13690830915) (lf 8707836088069808390212) (lf 3825410069)) (node (lf 4362543129) (lf 864777994706092062) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 7896125303430559924288) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 114360350015526) (lf 2056435) (lf 2056435))) (node (node (lf 8412526037914533249156) (lf 6420241635954756255760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 7527136365566029725736) (lf 4228243487) (lf 4228243487)) (node (lf 123710025179345) (lf 14362001486) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506479) (lf 134156257230956) (lf 3506479) (lf 3506479)))) (node (node (node (lf 909820592747806859) (lf 3178857) (lf 8707908120375079010326) (lf 909820592747806859)) (node (lf 96218744414351) (lf 86871619387416) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 8265105209906579554348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638249640) (lf 1130522266074546232) (lf 15638249640) (lf 15638249640))) (node (node (lf 83418980840614172431630340) (lf 810742495423397932) (lf 1071971067906097200) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 963853890657894424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 12080185396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 129751902421006) (lf 16309182643) (lf 16309182643))) (node (node (lf 14832279693) (lf 14362894422) (lf 9076843028238220197958) (lf 14832279693)) (node (lf 864792845495894168) (lf 112160789856286) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 9298122889031309770816) (lf 761931) (lf 761931)) (node (lf 17249042656) (lf 16509747248) (lf 17249042656) (lf 17249042656))) (node (node (lf 8486322024707362447522) (lf 95667175669776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441922744) (lf 92366493564968) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 1135024762163953750) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 1098955282677366796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 8560118002699601379364) (lf 112711552868493)) (node (lf 62125695688745) (lf 8264916047727113371672) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898132620) (lf 864786791201767470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 972891876976427088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 1008905279020490804) (lf 1108016358136594480) (lf 47832447049751)) (node (lf 135802102669491) (lf 6420241643651337650206) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 138550545711156) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615604) (lf 130851816718356) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 4362330137) (lf 7084234350616960499728) (lf 9076870055333542608976) (lf 4362330137)) (node (lf 1548459) (lf 9298167906335885885470) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 123151745450056) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 129755526299716) (lf 3244301) (lf 3244301))) (node (node (lf 128105521160359) (lf 864770298527350800) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 7084333445201925619756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 16845946950) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 1062927584633159694) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 9002839848374808018958) (lf 155653)) (node (lf 127555698237606) (lf 105562780467216) (lf 127555698237606) (lf 127555698237606)) (node (lf 1026932878448541828) (lf 783720900679024684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 16846274670) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3473785) (lf 8707836070477622345764) (lf 1171471)) (node (lf 26941055115281) (lf 7527055291976643887128) (lf 26941055115281) (lf 26941055115281)) (node (lf 100948774286038799349235726) (lf 9298023799943902789678) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 1071971067906097179) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118207768879251) (lf 918834384642531382) (lf 1153029269094957112) (lf 118207768879251)) (node (lf 135802102669463) (lf 774706002963824670) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 105565330604086) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 101165136543766) (lf 7986798679) (lf 7986798679))) (node (node (lf 4362280977) (lf 8264825971336519286800) (lf 9003056061838852423768) (lf 4362280977)) (node (lf 1466539) (lf 6420241649148895789096) (lf 1466539) (lf 1466539)) (node (lf 1126021967398977738) (lf 117655261069384) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3408153) (lf 114362497499206) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 1098959680723877908) (lf 4630683653)) (node (lf 59926672416805) (lf 79172354031632) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852103) (lf 864785691287486508) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 882787998591647766) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206245908618) (lf 79169669586960) (lf 8781623047872106397734) (lf 783713206245908618)) (node (lf 12282405043) (lf 819738702581776408) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 95665028497454) (lf 44535388905489) (lf 44535388905489)) (node (lf 131407344877742) (lf 1099008059235991579) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900690) (lf 1335368) (lf 1153049060304551992) (lf 7896026205551489900690)) (node (lf 31339772715033) (lf 7527082316872943042590) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973401685) (lf 12214730806) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 114360215797796) (lf 7852597305) (lf 7852597305))) (node (node (lf 88255274414894044227608610) (lf 9297870661063897497616) (lf 1153052362329145452) (lf 88255274414894044227608610)) (node (lf 1548469) (lf 6715425583125804515368) (lf 1548469) (lf 1548469)) (node (lf 6510338127) (lf 13690896460) (lf 6510338127) (lf 6510338127)) (node (lf 3260711) (lf 129756868477016) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 7969822184643240591382) (lf 13355835527)) (node (lf 1062952877763625100) (lf 6420178589958019465240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 918828887621337132) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161895) (lf 138001997414448) (lf 7584161895) (lf 7584161895))) (node (node (lf 1204243) (lf 810734798842003486) (lf 1071964470836232240) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 918817894384107544) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 7527136372163099492404) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 17181016076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 101715094462613) (lf 13087146062) (lf 9076870048736472842308) (lf 101715094462613)) (node (lf 106115288719529) (lf 864777997390446622) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 105558754050112) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675216444) (lf 134151559610406) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811084653856798556166) (lf 7527046280379342618640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 105564391079976) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 917582) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375413) (lf 17181818990) (lf 3375413) (lf 3375413)))) (node (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 6789149506826970382372) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 756688305919426584) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 123156845821996) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 891820486613844036) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876933) (lf 94563637682220) (lf 1071975465952673840) (lf 10268876933)) (node (lf 9002857885867424645268) (lf 1134990677303492632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 1008905279020580916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 82473304375316) (lf 8389566549) (lf 8389566549))) (node (node (lf 120958896734348) (lf 15033983072) (lf 8560262142076933308496) (lf 120958896734348)) (node (lf 499739) (lf 1134993975838097438) (lf 499739) (lf 499739)) (node (lf 680011) (lf 1135012667536048192) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 118759604551736) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 26940786663461) (lf 810727103401459728) (lf 26940786663461) (lf 26940786663461)) (node (lf 680003) (lf 1134999473396285480) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 138553498501216) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 8707836057283482812428) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 9076689875064563744782) (lf 1138821)) (node (lf 7181033515) (lf 963849490866438160) (lf 7181033515) (lf 7181033515)) (node (lf 98531217785703672605851654) (lf 7527082324569524437036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 137998104920076) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 3375485) (lf 1153051257985663012) (lf 43433863667727)) (node (lf 62125695672337) (lf 7084360455804573614104) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523156041) (lf 95665028399150) (lf 44535523156041) (lf 44535523156041)) (node (lf 1067481769849749676) (lf 140751447654427) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834823) (lf 13087719478) (lf 7969930289725995352120) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 9297933719155262193694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 12214403126) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928259766) (lf 118757322850326) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 303139) (lf 6198817656675055681552) (lf 9003074076237361938520) (lf 303139)) (node (lf 1548349) (lf 7895981175048344272936) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1135030259721961544) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 130855172161606) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 747680004737122326) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 79172354080784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 7896071249239915102252) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288473615) (lf 79170474893328) (lf 1153055656166457382) (lf 3288473615)) (node (lf 16308953267) (lf 864774696573861912) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 9298122879135705120814) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 1130538762775740532) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1253401) (lf 112163272900684) (lf 1153056756886061112) (lf 1253401)) (node (lf 35737953542169) (lf 810734801861902366) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 963875879145504832) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338862825528) (lf 130852890460196) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99517413531813) (lf 7084306408210998558736) (lf 99517413531813) (lf 99517413531813)) (node (lf 2072765) (lf 9297969753449839362088) (lf 2072765) (lf 2072765)) (node (lf 6375989279) (lf 123158993305676) (lf 6375989279) (lf 6375989279)) (node (lf 3440941) (lf 17181638744) (lf 3440941) (lf 3440941)))) (node (node (node (lf 891803995751956615) (lf 3490145) (lf 8560172038198548529174) (lf 891803995751956615)) (node (lf 61026184060943) (lf 7526983234382605828120) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 94565516820524) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161833) (lf 138004682096688) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161191059) (lf 86867056287774) (lf 1044943972181000240) (lf 14161191059)) (node (lf 134702322573461) (lf 83570400542744) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 864790092018352180) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 9529851918) (lf 1990771) (lf 1990771))) (node (node (lf 101165338640532) (lf 123151745450051) (lf 8707800060372300988486) (lf 101165338640532)) (node (lf 106115288703129) (lf 86868935376926) (lf 106115288703129) (lf 106115288703129)) (node (lf 15034163414) (lf 12885540928) (lf 15034163414) (lf 15034163414)) (node (lf 141304224719037) (lf 13288128560) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 96218610196615) (lf 9297933711458680799248) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806208975238779568176) (lf 92366493515816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942032) (lf 1135030259721961556) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 7969669056758351577100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11610988683) (lf 3408241) (lf 972867685371478052) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 9297915701458217795608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 8264952088618760306734) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712141) (lf 1130531062973005892) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 810731505810817156) (lf 1135001672419401772) (lf 1099005860212703280) (lf 810731505810817156)) (node (lf 65424767508503) (lf 6420223629252828135454) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 12080283700) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 101165002326036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 122606218043535) (lf 16913031292) (lf 1153040265822011472) (lf 122606218043535)) (node (lf 417835) (lf 86868935475230) (lf 417835) (lf 417835)) (node (lf 614427) (lf 1008918473160097864) (lf 614427) (lf 614427)) (node (lf 3326211) (lf 134152767569976) (lf 3326211) (lf 3326211))) (node (node (lf 57727649128487) (lf 98965710602256) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728707) (lf 117659019165736) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 16845537300) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 7969669057857863204878) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 8560262105793049591822) (lf 1204359)) (node (lf 11745452171) (lf 9664266256) (lf 11745452171) (lf 11745452171)) (node (lf 126458200121538) (lf 9297969755648862617644) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443547813) (lf 882783600545136654) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3473789) (lf 972868784883105830) (lf 87420906365063)) (node (lf 62126769446929) (lf 8264952076524132401176) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412361) (lf 8265060175009817395246) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 1130538760896692312) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 1008911876090257472) (lf 8560262128882793775160) (lf 118208171532435)) (node (lf 1515577) (lf 783713201815928862) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 12214452278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 134150485868566) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351843) (lf 6715326490739862650896) (lf 1153056759033544792) (lf 1351843)) (node (lf 4094074925) (lf 94569274638376) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 16912449608) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 118761215164496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3539287) (lf 891795194289455126) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 1008885488885170192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12101460473106039095364) (lf 105564659515436) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15638257831) (lf 1130512369261789222) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957261) (lf 9663963152) (lf 1062950674377408560) (lf 5435957261)) (node (lf 64324987412517) (lf 9298023787849274884120) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556881) (lf 123156980039726) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 9395634188) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 112157702848579) (lf 9076689904751377694788) (lf 3825410071)) (node (lf 3825639449) (lf 8264961087021922041886) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332425) (lf 12885491776) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693417238545760312) (lf 101166210285606) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 6641602578041397330052) (lf 8264898028930557345808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 688206) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 135255500439656) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624254603) (lf 3195235) (lf 8707800033984021921814) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 8264852997332330070040) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344237589254090412032012) (lf 94565516869676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638249700) (lf 17181925424) (lf 15638249700) (lf 15638249700))) (node (node (lf 1220629) (lf 10603749406) (lf 972891874627551280) (lf 1220629)) (node (lf 134702591025317) (lf 83570400591896) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 1008905279020531764) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 114358739402766) (lf 16443662515) (lf 16443662515))) (node (node (lf 118759605084308) (lf 688195) (lf 8781623065464292442182) (lf 118759605084308)) (node (lf 864792845495992488) (lf 8265060166213724373022) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15034163352) (lf 1135012667535818816) (lf 15034163352) (lf 15034163352)) (node (lf 9445872513899808129212) (lf 15838576688) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100617059360903) (lf 783705505637187600) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 918826690477129768) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 16912449620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 828739301008605196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112709673787525) (lf 3506545) (lf 1098968476816900132) (lf 112709673787525)) (node (lf 62125695688749) (lf 7527046284777389129752) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132676) (lf 100067235512366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 1130517868967493702) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447000599) (lf 918833285130903604) (lf 1099008059235991600) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 756691606333358110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 123157382692916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908754148) (lf 118757188632596) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 122058542669966) (lf 6420151563962208682000) (lf 1153049061915164752) (lf 122058542669966)) (node (lf 94905178124558540946620442) (lf 9298122870339612098590) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 7516831816) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 114362363281476) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999397) (lf 100065222246416) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412128261) (lf 1134999473396514856) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 2056240) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 1153012773601722382) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1089541) (lf 3539279) (lf 8781713106670514438158) (lf 1089541)) (node (lf 26941055131685) (lf 9298077826646756917264) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035945575395639430) (lf 8264961094718503436332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1130531059751780372) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 774698305241579536) (lf 140748628820006) (lf 96217938911367)) (node (lf 3691421747) (lf 7084369463003828371480) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412305) (lf 1008901980485697582) (lf 53331750412305) (lf 53331750412305)) (node (lf 61030076637231) (lf 1130538761970434152) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118209782210711) (lf 112155286896707) (lf 1153040264211398712) (lf 118209782210711)) (node (lf 3825655861) (lf 783713204097630238) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 117659958689846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815065) (lf 11006246948) (lf 7986815065) (lf 7986815065))) (node (node (lf 1351717) (lf 711647911196475408) (lf 1153052362060709992) (lf 1351717)) (node (lf 12953559213) (lf 7895990182247599030312) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 13690847308) (lf 1810637) (lf 1810637)) (node (lf 3326245) (lf 134154378182736) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 1062931982679670806) (lf 4764917767)) (node (lf 846771849111306380) (lf 9664593936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7181279307) (lf 963864884029227052) (lf 7181279307) (lf 7181279307)) (node (lf 16577781959) (lf 1130533259983028262) (lf 16577781959) (lf 16577781959))) (node (node (lf 114358941237388) (lf 83568521404440) (lf 891820483057057840) (lf 114358941237388)) (node (lf 64324987297813) (lf 1134990677303164952) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734800) (lf 7084369478396991160372) (lf 123159329734800) (lf 123159329734800)) (node (lf 62129722695729) (lf 114358605185036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5972893717) (lf 13691805772) (lf 8781623064364780814404) (lf 5972893717)) (node (lf 3825541145) (lf 7527136360068471586846) (lf 3825541145) (lf 3825541145)) (node (lf 48933972287513) (lf 8265060184905422045248) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056427) (lf 118758396592166) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113556504708) (lf 6641602564839673528336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 864783492666884136) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490649) (lf 123152819290190) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522863) (lf 135255768875116) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1155085) (lf 3211625) (lf 8781695096670051434518) (lf 1155085)) (node (lf 131403384971407) (lf 6641584554839210524696) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 963864885774172204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638233256) (lf 1130531062167699512) (lf 15638233256) (lf 15638233256))) (node (node (lf 10182981059645083369476) (lf 819749694678155308) (lf 1098992666072973360) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 9298122867041077215256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 8265060178308352278580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 130851414065166) (lf 2007157) (lf 2007157))) (node (node (lf 12617678988) (lf 123152819290147) (lf 8781713137456840015942) (lf 12617678988)) (node (lf 864792845361676440) (lf 86867056377886) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761883) (lf 117660629778496) (lf 761883) (lf 761883)) (node (lf 17249042624) (lf 2097200) (lf 17249042624) (lf 17249042624))) (node (node (lf 8486285992611741450374) (lf 7084360451406527102992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441906360) (lf 11274928168) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 14362214486) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 140746883989516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11610988677) (lf 3375481) (lf 8707691955289546227748) (lf 11610988677)) (node (lf 35737416622097) (lf 774702706307989528) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 864786791604420654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 1130522267685158992) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517438318590189256710) (lf 1135006070465912884) (lf 140753461166128) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 6641602572536254922782) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415315) (lf 864791188845625398) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908639412) (lf 17181081620) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 6509813785) (lf 684626313029550096) (lf 1153052360450097232) (lf 6509813785)) (node (lf 2056381) (lf 123155906297886) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 7516880968) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 130855037943876) (lf 3162383) (lf 3162383))) (node (node (lf 128105521160357) (lf 864770298930003984) (lf 128105521160357) (lf 128105521160357)) (node (lf 125358017388738) (lf 7527055302971760164908) (lf 125358017388738) (lf 125358017388738)) (node (lf 7315693605) (lf 16846028880) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 1071934784022118414) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 7305793436785970806798) (lf 155659)) (node (lf 127555698237604) (lf 918813493921644560) (lf 127555698237604) (lf 127555698237604)) (node (lf 1630279) (lf 95669054717996) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 16846323828) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3539321) (lf 8707908128071660404772) (lf 25840603766799)) (node (lf 62125695672361) (lf 783709905562746904) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929465358) (lf 105564793733166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 1071971068778758224) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301511) (lf 100061195821110) (lf 7969885253729721565240) (lf 87421443301511)) (node (lf 135801968320663) (lf 7895981169550786134046) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1008906378532159542) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 107762206408726) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509764625) (lf 684626315713904656) (lf 9076843038133824847960) (lf 6509764625)) (node (lf 2056371) (lf 7084324435803647606824) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1135024762163740744) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 118760544075846) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 6125057705276382412822) (lf 4630814725)) (node (lf 59926672416781) (lf 1134986279256702992) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 7527136367765052981292) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1130534358420930582) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206245908614) (lf 107212047974416) (lf 9076870032243798425638) (lf 783713206245908614)) (node (lf 12148170899) (lf 100065759117336) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 11677630510) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877742) (lf 1130537662727225452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026202252887867526) (lf 589891) (lf 9003074058645175894072) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 810734799580200990) (lf 3825655849) (lf 3825655849)) (node (lf 48934106603545) (lf 138550679928886) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852466233) (lf 118758262374436) (lf 7852466233) (lf 7852466233))) (node (node (lf 88255274378863047984037892) (lf 86871082516496) (lf 1153055660864077932) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 7084360464600666636328) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 117661435084876) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 130856380121176) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 8707691947592964833302) (lf 11208417415)) (node (lf 1433647) (lf 6641539518842936737816) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8265060173910305767468) (lf 1679437) (lf 1679437)) (node (lf 7047274537) (lf 138003205521456) (lf 7047274537) (lf 7047274537))) (node (node (lf 1543675923) (lf 864777994370547742) (lf 1098986069003108400) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 9298077831044803428376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 864790089736650804) (lf 7718215763) (lf 7718215763)) (node (lf 13577312605488510795824) (lf 81373390077966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119307280507029) (lf 138546787237955) (lf 1153052359644790852) (lf 119307280507029)) (node (lf 106115288719513) (lf 9298023791147809767454) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 963875879145553984) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050138345532) (lf 17181229094) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120682653817520134) (lf 774698306382430224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 918826688061177896) (lf 12819226783) (lf 12819226783)) (node (lf 141302345441489) (lf 16912449614) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391797) (lf 135256305746036) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731940491) (lf 3285391) (lf 8560036937906308562980) (lf 9731940491)) (node (lf 1071952929991475342) (lf 7895963151853741735960) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 1135001672419770412) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1130512371275055172) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147957909) (lf 1008900880973979692) (lf 1108004263508508720) (lf 12147957909)) (node (lf 1499191) (lf 10201464856) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 12080234548) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 90169885884436) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 138546787516483) (lf 8707836094666878156880) (lf 1302559)) (node (lf 1007677) (lf 10603839518) (lf 1007677) (lf 1007677)) (node (lf 1007699) (lf 12885819456) (lf 1007699) (lf 1007699)) (node (lf 3162371) (lf 127555697705016) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 8264952072126085890064) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 11274977320) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 16912449648) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 1153055654421626892) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 8781587005880947834894) (lf 1204357)) (node (lf 11745468587) (lf 1008885487811231760) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 810742496564248620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1130534357749841932) (lf 15906676933) (lf 15906676933))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 9076870031144286797860) (lf 81604190059559036492267526)) (node (lf 35737416572945) (lf 7527082313574408159256) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412365) (lf 1135002771931070510) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930401964) (lf 1130531064315183192) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118207768879239) (lf 107215269199936) (lf 8560226100085774745656) (lf 118207768879239)) (node (lf 9076626847213796245654) (lf 94568603549726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 8265060179407863906358) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928128694) (lf 127553416003606) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 319523) (lf 6346391609265000529936) (lf 9076870059731589120088) (lf 319523)) (node (lf 4362575925) (lf 8264916056523206393896) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 15033172040) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 134153707094086) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 7969741119849947774998) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 1134986279256752144) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745221) (lf 8265006130714777223212) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1130531060825522212) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957263) (lf 1008885487811190800) (lf 936849882931986480) (lf 5435957263)) (node (lf 8929043885775664726162) (lf 7896071238244798824472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 117659421818926) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 140754334679156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910037) (lf 112155823800387) (lf 7674737355146901635140) (lf 1677910037)) (node (lf 4362543157) (lf 9297969747952281223198) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 1008911876090298432) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862694456) (lf 134151425392676) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 95119098552453) (lf 756683907067609104) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 98967321215016) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 13691125836) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 129757942218856) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006739467) (lf 3514795) (lf 8707745990788493377558) (lf 1006739467)) (node (lf 61026049777679) (lf 711652309242986520) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 11543363628) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 138005219033136) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 1008893184392585246) (lf 1062958370958917680) (lf 12013723795)) (node (lf 103916265447589) (lf 10201186328) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 9298023803242437673012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913395) (lf 101164599672846) (lf 7986913395) (lf 7986913395))) (node (node (lf 118757524684948) (lf 7516880963) (lf 8781587036667273412678) (lf 118757524684948)) (node (lf 101716973658265) (lf 10603790366) (lf 101716973658265) (lf 101716973658265)) (node (lf 123159866687640) (lf 963875879145603136) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304224653501) (lf 13959299120) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005338443943) (lf 94567664025616) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197744825) (lf 1134999473396187176) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564909264) (lf 15033172052) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522869) (lf 6789140486433576091660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13758472331) (lf 3441009) (lf 1044925280483147812) (lf 13758472331)) (node (lf 26941189365801) (lf 92369177608216) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323533) (lf 98967723868206) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930564993069) (lf 1130533261996294212) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1237015) (lf 11543273516) (lf 1108013059601662000) (lf 1237015)) (node (lf 65424633159703) (lf 7084306415907579953182) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 117659824472116) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676543674628493180980) (lf 107762072190996) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 104464276177038) (lf 5829855753602429288464) (lf 8707908152260916215888) (lf 104464276177038)) (node (lf 1007667) (lf 1134993975838146590) (lf 1007667) (lf 1007667)) (node (lf 104576584825608356753915930) (lf 112157702848584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 135252279214136) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999399) (lf 819734301850910736) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 1008898683024703528) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 16845553686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 8781325797102559870990) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 8781623034677966864398) (lf 1597575)) (node (lf 15772016811) (lf 918813494458548240) (lf 15772016811) (lf 15772016811)) (node (lf 117661100425350) (lf 98967589650476) (lf 117661100425350) (lf 117661100425350)) (node (lf 15369543845) (lf 1130531059349127182) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 3506557) (lf 1044926379994775590) (lf 96216999387271)) (node (lf 91880723694654925561987088) (lf 810731503327019032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843434569) (lf 918829989012013102) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929839) (lf 1130533264412213352) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782145171) (lf 1135012667535679552) (lf 8781623057767711047736) (lf 118209782145171)) (node (lf 35737953558581) (lf 783713202218582046) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1008906378532257846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913385) (lf 135249997512726) (lf 7986913385) (lf 7986913385))) (node (node (lf 1368227) (lf 7084261372214724771856) (lf 8781713156148537688168) (lf 1368227)) (node (lf 8389107765) (lf 6715398561528040243240) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 112155823816780) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 127557308317776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3211609) (lf 936831191234248726) (lf 1543626759)) (node (lf 95119232770189) (lf 9298167898639304491024) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532530700077023300) (lf 918828887084433452) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577847527) (lf 1130517866820010022) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436219409) (lf 9664225296) (lf 1071957873766367280) (lf 5436219409)) (node (lf 31339638464533) (lf 105563317338136) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034097868) (lf 1135002771931398190) (lf 15034097868) (lf 15034097868)) (node (lf 62129856913457) (lf 101164465455116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972893719) (lf 112163273179212) (lf 8707800059272789360708) (lf 5972893719)) (node (lf 35737953443865) (lf 819742001116659742) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 918839882334961728) (lf 6510288981) (lf 6510288981)) (node (lf 1024123) (lf 107763280150566) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113757855906) (lf 756683909751963664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 100066832859176) (lf 4228309039) (lf 4228309039)) (node (lf 6510321753) (lf 1008923970718318670) (lf 6510321753) (lf 6510321753)) (node (lf 3408175) (lf 17181769832) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11476787339) (lf 3309923) (lf 8560262110191096102934) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 711652311524687896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 1135001672419541036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541542568) (lf 1130511270958104632) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801122323) (lf 13087522846) (lf 1044949469739221040) (lf 46732801122323)) (node (lf 134702591025301) (lf 1134990677303263256) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 98963563282484) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 118756785979406) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 1597524) (lf 8707908146763358076998) (lf 253979)) (node (lf 864792845495992472) (lf 918821192918990878) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778333) (lf 12885590080) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 15972810800) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875364007) (lf 8264925050528321617936) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 9298077839840896450600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1008923971792142422) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 891789696731316236) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11611021453) (lf 3178869) (lf 140748494602276) (lf 11611021453)) (node (lf 35737416622121) (lf 774702704026288152) (lf 35737416622121) (lf 35737416622121)) (node (lf 8117504253868195217548) (lf 864786790799114286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722466349) (lf 1130533262130511942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650327059) (lf 98961281540148) (lf 140753326932016) (lf 30238650327059)) (node (lf 101717107957927) (lf 9297915704756752678942) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 1135006070466281524) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041812513980596) (lf 127553281785876) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 999903581552427150) (lf 6641512492847125954576) (lf 8781713142954398154832) (lf 999903581552427150)) (node (lf 1564861) (lf 117658348077086) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 138546787237960) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 118760409858116) (lf 3547567) (lf 3547567))) (node (node (lf 57728186064937) (lf 864770298124697616) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 11275206696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 16845832248) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 828740400520232974) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 2483134469) (lf 3375445) (lf 9003074035555431710734) (lf 2483134469)) (node (lf 24741897609229) (lf 112159850332176) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 819749697698054188) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1130534358286712852) (lf 7986815079) (lf 7986815079))) (node (node (lf 6420178585566483398790) (lf 810727102260609040) (lf 9076626837863919976486) (lf 6420178585566483398790)) (node (lf 3557187603) (lf 7527091320773662916632) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434513) (lf 95665028448302) (lf 62127843434513) (lf 62127843434513)) (node (lf 61029808201775) (lf 140754334580840) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 118209782145159) (lf 5235081283) (lf 8781695115361749106744) (lf 118209782145159)) (node (lf 35737953558569) (lf 9297942726354516951070) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 9298167919530025418806) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 101166076067876) (lf 7986815033) (lf 7986815033))) (node (node (lf 29140078370853) (lf 711647911599128592) (lf 9076897090125446414440) (lf 29140078370853)) (node (lf 1581245) (lf 8264925063722461151272) (lf 1581245) (lf 1581245)) (node (lf 2072797) (lf 1008918473160163404) (lf 2072797) (lf 2072797)) (node (lf 3162407) (lf 135253889826896) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 1071939182068629526) (lf 4765048839)) (node (lf 1062952877763674276) (lf 138548129792016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5167996939) (lf 94565516771372) (lf 5167996939) (lf 5167996939)) (node (lf 16577781927) (lf 1130534359494672422) (lf 16577781927) (lf 16577781927))) (node (node (lf 114358941237388) (lf 1134990677303123992) (lf 972885277557686320) (lf 114358941237388)) (node (lf 93089501971846011145191444) (lf 10201137176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15034097808) (lf 8264961099116549947444) (lf 15034097808) (lf 15034097808)) (node (lf 62129722499121) (lf 118756651761676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 48932092846101) (lf 5637783619) (lf 9002983993249698086980) (lf 48932092846101)) (node (lf 106115288719541) (lf 864777995108745246) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385241) (lf 918839884616663104) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 127554489745446) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 6715389541134645952528) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 864783493069537320) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 1135030259721961550) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 17181802604) (lf 3178801) (lf 3178801)))) (node (node (node (lf 42334217674763) (lf 3244397) (lf 9003074039953478221846) (lf 42334217674763)) (node (lf 105015105872015) (lf 6715371531134182948888) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 117659287601196) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 1130534360702631992) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 864785690951942188) (lf 140751447654448) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 117657945423896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 918833287546896436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566579) (lf 134149948997646) (lf 8389566579) (lf 8389566579))) (node (node (lf 14765162636) (lf 1135030259721961539) (lf 9076870049835984470086) (lf 14765162636)) (node (lf 516157) (lf 963857187447881758) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1008911877164236864) (lf 778323) (lf 778323)) (node (lf 141304157438144) (lf 107764488110136) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8486322021408760414342) (lf 810727102596153360) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 963862685006069800) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 138552827412566) (lf 1876131) (lf 1876131)) (node (lf 3473723) (lf 8707691942095406694412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13758472325) (lf 3408249) (lf 9002839860469435924516) (lf 13758472325)) (node (lf 62126769446959) (lf 9297933715856727310360) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898083468) (lf 7896071250339426730030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824868412175078228012) (lf 1130531063778312272) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 84023517546404981246148614) (lf 1135014320561684532) (lf 140753863868464) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 7084324430306089467934) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 7527136373262611120182) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 90170020102166) (lf 2023543) (lf 2023543))) (node (node (lf 4362330129) (lf 7526956208386795044880) (lf 1153055658985029712) (lf 4362330129)) (node (lf 1564851) (lf 1134993975838375966) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 138546787287112) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 134153572876356) (lf 3277077) (lf 3277077))) (node (node (lf 101166412513444) (lf 8265006115321614434320) (lf 101166412513444) (lf 101166412513444)) (node (lf 112163408068740) (lf 783720898799976492) (lf 112163408068740) (lf 112163408068740)) (node (lf 7852564549) (lf 16846094424) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 1098956382188994574) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 7674737325460087685134) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 79170072281104) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 7084360466799689891884) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 16846340214) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 3187075) (lf 1153049058962374692) (lf 43432789811215)) (node (lf 35737416605713) (lf 95667712540696) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929432590) (lf 95663149350958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598604) (lf 1130537660848177232) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615985504407) (lf 1135007169977540662) (lf 9076689898154307928120) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 8264916051025648255006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 100063074910262) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 108861718052886) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6510092313) (lf 9297843639466133225488) (lf 1153049062452035672) (lf 6510092313)) (node (lf 2056363) (lf 774711499716657192) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 14362001480) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 127556637229126) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 738672805482364950) (lf 10000375941)) (node (lf 59926403915789) (lf 9664315408) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 864785691690139692) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 1107967979960582166) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 918813493921603600) (lf 1153052357631524902) (lf 783713206178758790)) (node (lf 16308936883) (lf 864774696171208728) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 8265105211006091182126) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040935598) (lf 1130537662861443182) (lf 16040935598) (lf 16040935598))) (node (node (lf 7896026205551489900678) (lf 1597512) (lf 9076897063737167347768) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 810734799982854174) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348809) (lf 918839882200711232) (lf 53332287348809) (lf 53332287348809)) (node (lf 7047159865) (lf 127554355527716) (lf 7047159865) (lf 7047159865))) (node (node (lf 88255274414891845003001860) (lf 6346436645261274316816) (lf 1153056760509939822) (lf 88255274414891845003001860)) (node (lf 1548461) (lf 810740297540993064) (lf 1548461) (lf 1548461)) (node (lf 6376054863) (lf 1008918474234003532) (lf 6376054863) (lf 6376054863)) (node (lf 3375405) (lf 134154915053656) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 9076626829067826954262) (lf 13355901063)) (node (lf 26941189316623) (lf 7084261376612771282968) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 918828889500385324) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161893) (lf 138004279394352) (lf 7584161893) (lf 7584161893))) (node (node (lf 10134659219) (lf 918821190502998046) (lf 140750642249776) (lf 10134659219)) (node (lf 101716973740197) (lf 112160387203096) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 864790090139303988) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488242360368) (lf 90169483231246) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119309428007063) (lf 639043) (lf 1153055658179723332) (lf 119309428007063)) (node (lf 101717107875993) (lf 105563719991326) (lf 101717107875993) (lf 101717107875993)) (node (lf 103971162662587912732344344) (lf 105560633098304) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 114852565098911132447113276) (lf 12348489776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952352403462) (lf 8264916043329066860560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 92364614467624) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 14362001492) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 17181868148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 95117487743115) (lf 3342703) (lf 828752495148138532) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 8264898033328603856920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 11543642156) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 1130517868833275972) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190661) (lf 94565516730412) (lf 1062977062656868400) (lf 99516071190661)) (node (lf 31339772698647) (lf 138548666662936) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1008905279020630068) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852564533) (lf 91269397528596) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080563215) (lf 917571) (lf 8781623070961850581072) (lf 2080563215)) (node (lf 516147) (lf 963857187447930910) (lf 516147) (lf 516147)) (node (lf 679963) (lf 138551351017536) (lf 679963) (lf 679963)) (node (lf 3187075) (lf 129754720993336) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 810727105280507920) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 8265105207707556298792) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 16845471756) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 7305586271203111387150) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 9002947934765865107470) (lf 1335429)) (node (lf 11611234443) (lf 79172353982480) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768159698950) (lf 8264952087519248678956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 1130494775464869902) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 3416479) (lf 1153055656032239652) (lf 87420906365067)) (node (lf 62126769446953) (lf 810731501045317656) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434573) (lf 11677532206) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 1130534362850115672) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782161559) (lf 918839882200670272) (lf 9002947957855609290808) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 7084333437505344225310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 9298077847537477845046) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 129752439291926) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 352291) (lf 6420178585559972954128) (lf 9076897081329353392216) (lf 352291)) (node (lf 4362575917) (lf 774711502401011752) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 138546787516488) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 135253218738246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 8781397859094644441110) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 9664364560) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333810761) (lf 864785693971841068) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 1130533259848810532) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398543) (lf 79172353941520) (lf 972878680487821360) (lf 44533509398543)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 1008901981559586862) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 140754334695542) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301653) (lf 112163272949836) (lf 7969885260326791331908) (lf 31337759301653)) (node (lf 31339638497305) (lf 98966650126366) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106505241) (lf 105560633049152) (lf 48934106505241) (lf 48934106505241)) (node (lf 13872483031964266987576) (lf 17181212708) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 99517145063557) (lf 7527028265980833103888) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 7084369471799921393704) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 138552156323916) (lf 15101321375) (lf 15101321375)) (node (lf 3506477) (lf 130857453863016) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597722763) (lf 3539297) (lf 8781532967083465801750) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 711652309645639704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 963864884029325356) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047028777) (lf 17180262427) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161207443) (lf 1134993975837745182) (lf 1107994367903711280) (lf 14161207443)) (node (lf 103916265447573) (lf 963853888913047576) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 105565196386356) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 107761669537806) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667668) (lf 138546787287107) (lf 9076734941847163109446) (lf 972878684850667668)) (node (lf 106115288604825) (lf 918821191039942686) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564376728) (lf 1008911876090396736) (lf 14564376728) (lf 14564376728)) (node (lf 9445872513900345131228) (lf 14496235568) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100616656707719) (lf 7084333429808762830864) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728441) (lf 11274879016) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214430691536) (lf 138546787516500) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359031) (lf 7305649320498383061004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731940485) (lf 3457393) (lf 1062939679261065252) (lf 9731940485)) (node (lf 35737416622125) (lf 7084324427007554584600) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 7084369475098456277038) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722662989) (lf 1130537660042870852) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 30238650343447) (lf 1008901980485607470) (lf 140753058463792) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 756691604454309918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1008905280094470196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 108861583835156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 122056462221454) (lf 6198790635077291409424) (lf 8781695128555888640080) (lf 122056462221454)) (node (lf 352283) (lf 10603888670) (lf 352283) (lf 352283)) (node (lf 1827037) (lf 1135019264605519944) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 17181376568) (lf 3416479) (lf 3416479))) (node (node (lf 31339370061861) (lf 819734302253563920) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 9298167911833444024360) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 16845668388) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 9076473702282449567758) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 9076770939857856561166) (lf 1204363)) (node (lf 8633859947400709554314) (lf 8265060158517142978576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126457193447558) (lf 819749695013699628) (lf 126457193447558) (lf 126457193447558)) (node (lf 9003074085041038983332) (lf 1071934784895041550) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938927759) (lf 3539325) (lf 1071947978161651750) (lf 96217938927759)) (node (lf 91882494582086001678942224) (lf 9297969744653746339864) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523123217) (lf 112161863598126) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856897071) (lf 1130534363923857512) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615985488007) (lf 12885450816) (lf 9002983986652628320312) (lf 100615985488007)) (node (lf 31339772813353) (lf 7895990176750040891422) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 12214501430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913369) (lf 17181098006) (lf 7986913369) (lf 7986913369))) (node (node (lf 1400995) (lf 711647910793822224) (lf 9003074085033454960744) (lf 1400995)) (node (lf 8389107757) (lf 7084333443002902364200) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 1008918473160114252) (lf 1843421) (lf 1843421)) (node (lf 3260709) (lf 129756331606096) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 972859988790083606) (lf 2617368583)) (node (lf 130303739125901) (lf 123154966773776) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101532535098593321030) (lf 94563235069996) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040911047) (lf 1130522264866586662) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 13087408144) (lf 1098979471933243440) (lf 114908697059469)) (node (lf 64325255864357) (lf 1008889885857742872) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734800) (lf 11677859886) (lf 123159329734800) (lf 123159329734800)) (node (lf 62129856716849) (lf 107761535320076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48932092846103) (lf 1135019264605519939) (lf 9002947964452679057476) (lf 48932092846103)) (node (lf 4362543145) (lf 100066161770526) (lf 4362543145) (lf 4362543145)) (node (lf 53332287332377) (lf 918839882737614912) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072827) (lf 108862791794726) (lf 2072827) (lf 2072827))) (node (node (lf 8412490009117514285188) (lf 92368640737296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 864783492264230952) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 117655261069390) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 130857722298476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624270987) (lf 3342691) (lf 9076770944255903072278) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 9297870665461944008728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 11543412780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542568) (lf 1130517868027969592) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801155093) (lf 11275624488) (lf 1062963868517138480) (lf 46732801155093)) (node (lf 134702322458773) (lf 10201235480) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1135006070465953844) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 127552879132686) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684796045) (lf 14362001475) (lf 8781695123058330501190) (lf 12684796045)) (node (lf 833265998702641304) (lf 9298077834343338311710) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761939) (lf 963875880890449984) (lf 761939) (lf 761939)) (node (lf 141304224555201) (lf 16375513136) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6715398561535624495238) (lf 783705507516235792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441922748) (lf 112161460944936) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 123159664394326) (lf 1925349) (lf 1925349)) (node (lf 3522871) (lf 972854491231944716) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13758505101) (lf 3277173) (lf 7231952429390097743908) (lf 13758505101)) (node (lf 26941189333009) (lf 7895981166252251250712) (lf 26941189333009) (lf 26941189333009)) (node (lf 8707800064226900869260) (lf 7527136368864564609070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930162339885) (lf 972891874627551259) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 47830836371463) (lf 107214463991860) (lf 1099009158747635760) (lf 47830836371463)) (node (lf 101717107957911) (lf 92369580261406) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 12080513076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138554908754100) (lf 129752305074196) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 2080579601) (lf 6715299469142098378768) (lf 1153051260938453072) (lf 2080579601)) (node (lf 1548467) (lf 1008893185466564638) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 639048) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 101716168335525) (lf 7527136352371890192400) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115941660810297348) (lf 138549740404776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 16845930564) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 972855590743572494) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 4630618117) (lf 3391829) (lf 9076870019049658892302) (lf 4630618117)) (node (lf 59926403964965) (lf 79170474983440) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964805) (lf 9297978762848117375020) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 82466593529878) (lf 7047274567) (lf 7047274567))) (node (node (lf 711647915559436422) (lf 79169669324816) (lf 7969876236634862157862) (lf 711647915559436422)) (node (lf 7717953587) (lf 819738700300075032) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 11677581358) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 1071986461069115419) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6715326495144419672198) (lf 5637734467) (lf 9003056044246666379320) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 95668115193886) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 123157516910646) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 107763145932836) (lf 7986683961) (lf 7986683961))) (node (node (lf 29139809902597) (lf 8264852992934283558928) (lf 1153055660595642472) (lf 29139809902597)) (node (lf 16980123837) (lf 783718701655769128) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 112157702914124) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 17181573200) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 1107967979624464406) (lf 10134610055)) (node (lf 1062944631225090188) (lf 6198817661073102192664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 1135001672419442732) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1130537658029604902) (lf 15503777959) (lf 15503777959))) (node (node (lf 13959831694) (lf 10201096216) (lf 1044942872669356080) (lf 13959831694)) (node (lf 93091568025198314593337380) (lf 918817892505059352) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734800) (lf 100067638165556) (lf 123159329734800) (lf 123159329734800)) (node (lf 62129454063665) (lf 127552744914956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 123151745400899) (lf 8707908145663846449220) (lf 5973155865)) (node (lf 101717107974313) (lf 864777995511398430) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288969) (lf 9298077853035035983936) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347548) (lf 129753513033766) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 30239724216359) (lf 7084324422609508073488) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 8265006128515753967656) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 15033172046) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211569) (lf 134156391448686) (lf 3211569) (lf 3211569)))) (node (node (node (lf 42334217707533) (lf 3309933) (lf 9076897045045469675542) (lf 42334217707533)) (node (lf 131403384938639) (lf 7084306412609045069848) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 1008900882047959084) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 1098979471933243419) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 94562832375852) (lf 1044953867785797680) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 1008889886931681304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 9298077846437966217268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679253) (lf 135249460641806) (lf 7852679253) (lf 7852679253))) (node (node (lf 14765490324) (lf 15033720928) (lf 1153052359779008582) (lf 14765490324)) (node (lf 499763) (lf 1008893184392675358) (lf 499763) (lf 499763)) (node (lf 778315) (lf 9298167925027583557696) (lf 778315) (lf 778315)) (node (lf 141304157438144) (lf 108863999754296) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8486322024707295297670) (lf 7527082309176361648144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 1008898681950863400) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1135030259722092640) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 1153022669072302092) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13758734477) (lf 3424633) (lf 1153029267752779812) (lf 13758734477)) (node (lf 62125695688721) (lf 94568200896536) (lf 62125695688721) (lf 62125695688721)) (node (lf 61028331806791) (lf 8265006131814288850990) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 1062963868517138459) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87421443301523) (lf 12080144436) (lf 140753998102576) (lf 87421443301523)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 864791189248278582) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896983) (lf 91269531746326) (lf 7986896983) (lf 7986896983))) (node (node (lf 6509813777) (lf 684626313432203280) (lf 8707908156658962727000) (lf 6509813777)) (node (lf 1564843) (lf 10604118046) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 688200) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 135253084520516) (lf 3162391) (lf 3162391))) (node (node (lf 127554691580068) (lf 864770300809052176) (lf 127554691580068) (lf 127554691580068)) (node (lf 1026932878448541828) (lf 7895990184446622285868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 16846225512) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 1107963581577953294) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p33070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17543514a53a552294c0c4817f148d294e9548a5302fa2aba954c177030a060c5a052a78e161c241828512a54b0c0c28952a38b5e171a950c04f013d083e0cb820f00314a7e31686a0a53b0ef41e8440b8c560f7c205529ba5361c8c3909118a537449c393918ea53318dc350529787be00f42065295807a3e3243bc86510ed4a4e1518388a2271c6438b9112a523065431c85eca51f033c27e84cc93c718e4350487990f227a437189e290f31b943748a2c8f8321e43e0528d8ca2070c35388588f7b221c3de528b884a37e2944c20d04c14a1e26c9285912220864408820a37f1cd48df52838bda1ce436a8582a50318b432a41a9831648740d4527f87620f2a93eca690c9e2ae243fc8910e5a1dc63b8887ea29f1c148a7527b87221d0293cc58b0e7d0fd61ee83f48ff7221c3fd5277831606923a0c7350e8125be4b7833913551a9613086a48e7f1cd439f52758e6a0e543a052738c5a194a938c73924e11de63bc8794a4e31b442c1526f82e20f14052526d887216242294abb87862aea22dc3970cf21d1222ac4550ab2116a935c5870a6616da934c5910ce246fa911d2230f151d4e2cc875287b71cdc3a887530d9e182c2f643d987b60dd41ec5267805e0ff2932c6650885498e02984610101106e023841a8f0b22043c2441b87ce143c31d841aa4c3181c1fd525f832a0bfc0fc81dca4bb17dc0d2441987ce106292dc05504b202728b8c2ab071144461518308a21b00bc075510ba2e2442c886871b222145c692d91630e3e45c292dc7270e3a45a292cc0c7024910561f38414a4af083411d4863910e218a92ac61500620ffa3fbc8410fed1e4e4448792a4a70c5452d44158a0a1052928c6312495106628284188f3703241c4476d8eda1e6a927c057013d49361f38414a4970f9c20b52498c6e18fc131524387ce490a3c6c4830ee61e32923c65f0d414916916888aa48718fc20b52418c7a077291fc19503bd48f6063811ea477165c8d848139026226442152398bce1bd291bc20d04cd48d61f3841aa4670f9c31f841aa463065431f81dea45f0e741eb477990f21de2916c899102521763fa877d90ca1df23e6c87910b91dd63ba87cca4571cdc3a947f391121fca914c63f03b920a64218817913220a23b9c773102d1ea644787a8a44f46ec4225225905222644454831909a20c2911c771105948862cd921f873a058290ec7f710821e628fcc39b23e120d63f98889106946ce2cd91b2a3db167490e4c8d8fe6222442d47b3896616f42c984890f6647e40528d911426323c6bb91ed0d3209fc646875b1a663fec0c180a3157a05c41d58161020a01b40504c8d942647b42c987571b261dbc646521d8756058290dc6e5072a1d0a8fcd1f91b214866325819d20d9485632f8688a3f347e41ce92190b2612cc3d991f90eae48548d9816108da0f441a78659179e192c62090e70ce6364a90cc593096647e43ab92150b8a058423691b31b26310455e867321c214f46bf52178f8e220444852159b22284c1458c8ca42718d43505211841a098a907c62f0ca548362ea870a8cb714f46bd46598cb2175432d520b8bc2179c35052098baa175c35052078c6a1c2a902c64b179d480e316865890df1dcc437520183fe2f3a8ffc39b07a147f61a783d0a3f70d2c8da51f98f6612cc2de85930eb634cc39b91db075605840af91f523e611840368583019600648f091f7942605f45a651f580fa05828f9c19703320e228f8c20d048147be1968cd8a3db020c0438173169947368e68a0f050e30f28f5c4410b0547a632586c6a3cf0ebc85751e58eee0f2a8f1c1ab074208ea8f0c09b02e5477e0678170a3bb1f943e2c88f0f89476e1f483eb0b05476629184c309b9475e26184f2a3ab46f436451d38ce622328e8c673045d473e151820d07420e228e6c28905262702446c735065a1b941e587410eef46ec3f2476f8e6a0e5c33986c510d221ac3bb876f102622343a285552371472e1d180e502bd4726507817d1695471e0b0815d074603aa857c29b05dd35d61a381509577041c0b84a718c0a194a428c61108011aa63c886a7910e1e72052c6a70bbe1aa2051c0a3002202923d9c4b309122aec50987b302fa34ca3d9c7b307862d323d9c7b31b211fb63ba87ec8f671ecc68547bb8eea1eea3d9c4b309122aec5098a710f660f145a647b38b260eb4699829306420f2c3f187770f660eb46bb8c8f011235d23b3c76710a2174a538c5930b8a12cc509838106ea05840af846d14e20e3c1c9828b072e330469880e50eaa2a9c69482d5064e14f48574a71a366308c0c1838d14e1322e08581509577164c3ab83bf079a0eec1de8abb14251ede43887b695772d341ba81771576322c55c8d731a0e46cc0b0815f011230f403680e504e2028c8e48cd495770eb455d91c70eee1ecc6bb8087191e35d613f869904aa0824646d1b318812aee1ba8d751a12323455d816102be021c13f806d01ca028c66b91c986363fd28e3cd77238e1a6464751c790d2323c13f91b30d8a19cc6204a71a366057c53880e51811471612a8869238722643d951c1818e00628dfc6c50e8a46f643591bb911e22323c4c8990f111e3e426878ea373156424251b7869246d61cc83d0a36701fc8d8c3a702c146be2f385d7075616740af875501ca1be28d6c27d0d321b1a8d5c43f08e5) (ReplayFast.packedGroup 6 0x85a9afc3bf07ad4d763169358a6b7166c9a553598c0619529abc5950e9d4d561bc816085ef0bdc09253538bfa0fda9a8c24703854d3e1ba8310a69b181c1ff534b873a057a99bc3bf02d94c9e15280d0a6470aa40685063a0c607ac83352f78b360572976c5af02dd4b6e2208058978b2f245e284a517954a9e2fa8650a51b18341ff526d80ca0062934d20924e54976905933ca437165c1d18160a0db165c0ae5065a0da07a483251f58c72076a8f3d1db266d478631e92a6a3a31cd493451af8c424a32889c5f1264d22661cb92da911f1cec8d74887872e47423c0c3e50f0122060a492f690e31ac499148578e2a444a42ac18b24b9116e39a845a909b1234936484b8b3647d23a3c7350e8d068e0c581a2834f062c0d343f987ba0fe2420c31523cd05a60aa8168838f06340e341c1831a0702206c3df0819070e0c681c2907f0f148f0483d8e6a486a3a1c7350e85103e1ef840e8e8b1cd43a247ef885a4bb23ebc7ef0fad1e1e3f787868fbb21343ee4825909a212a40cc84d1049203e42688188fc32134407476b8fc21daa3b4c8410ed12036438880c900b21c440248039102200a3e3c8810f8d1f6e44787da8ecb223c3b24809911e202241bc899106d1f3e44c87ce800f221c00345d390ae174a41dc8550ba515b641d856c907320f42b64837906e15b23eec83f0ad91f6e41c856c86e71f741b947658fb60dca003c765000d1da63b480068ed71dac00352f38e92182c97953498bce1a229a3c63708254be60a492f8a5a3165c95142e387ce0b8a0efc19503bd4a3e0c992d0834b17ec0d2526787d64a3a205c03d081549961f492648ea71cdc3a9526187ca499a8ffc3bd23fd10560238414a4bf0f949304419808e106292dc04124b5085e0cb821683b706540ed41d9832a0762221c3e9088506ee0c981ba8373064c0dc41b5832606d20dbc193036d075e0ca81d687fb0f941fe47518e6e1d423a7c7370e9d0ab60cc82ac899b0fac26641b3832606ca3aac7370ea90ffe1f283fe87f70f941fd4305808a0c1292ac04524bd48c6024923090cb0f9492a478188d60ffa121c0ff003108fe11f83790485143601c818d0a1a1e0443252ed80464bb2946c1eb25194d1631b924aa687197c34348898c1a22228e7c3c1239d1e963f087a4a64f07d49935341888211e299fc2f507114cf631a8708a51b063412486b52519490602b80a0860b06541829240a6770654180863d03b11a462cd8690a60f065498352e38c764b8a99cc845103f223c40f52ed87ba17d49765337a4e2160c06784cca467012491953358196160a999c18d049a070a1fbc3dd07ed07160c681c4a6630e941c452b5808a065418292b4a5eb063497a5229832a0c04914482d8ada20b4440883aa65f010c91a532d8bea186c35a8650a60f18f4983532b8c7a1c22994c7490d0d4c9e35d86508a1b031409880fc8a0f14342835315808e4c52992c04325411dee443877aa64708942fc844f0cf51e763ce829690cf1a7c3d287e110cd4bfe30392fe8fb322643ec8372a5c318c497053218c5e195c2ec870aa63f07e432c531d8c064c2215cc2b909ae036298dc6cf0e154c660ca922888030f9420053178c5e19523dec38304c11e763de879c8eff221c3bf488987ca2222167c2d50df10b2616782c9071119ee32e867aa62b18c420c531385ee0e22444c02b111111be23784630b05141e2838582a62318cc32b530f821e0542444c47107fd214e44488530ba507760ca81dca61b18c4985c6070cad4c2632f868aa60f0c040ee52598286496297fc3e525fd4bc69788686a60b180c3295303842a0e22980c18d0c520bb40e252ff805e100292fc63324bd4bf6319865290a30f9430384008c4f0f7c31384e708190056004801510a14bee3f987fca5f3002400992f785aa03aa280c5e70d5513f628084fd0b054bd612481c2a5e71a24978c5e70de514661ee85fd09a60fda28bc5170aee1462977c02f0295490e0249242a5db13541fb52eb87ca2142187c2ed25cd0c36186837d061d03ee01a816701f54ba63028656a5cf0634432411f801a002408f48658c4200e40e2441387ce104a3c0c7a3082f21943c042e38086105a16fc2e306ee0b7a914c04924514b9608485b10a294b8e2818412a5c3181c329412787220e341c78c128247049c0098122a5bf064c01481b2a5bb0cbc18b832915351bee19d833715151bde37d85d90ded1a4600b806d238d1a3634885d70d194b6e39a859100be116c33c822f25b3224c3d6c8710f594b5e37286e91aa54b563ad85cc8f631fbc3d852d384120952968c61503751dbe24e828b0edd4b3e32f86a2a59b0dd4965c5af02e50bf62ca875a85f30bf417c838883bf0f0c1e281dea5934b24558817d14a94b260bb818316854b1e1e083068243031c09052c58baa175c35152c3893a022434c900ca583127425884a91b2d4afe8b391630d5a45920d2c18b003a089c0d252bd818e03aa95dc04f01414ae602780808e231cdc3ae470d8e1a178438850d5a1ae436435690d4a3bf477c2c14b7796ee2b7c0bf8a5496ef05dc0c28b76a56f065495ac63d03bd4ace1de9236a1a7436c86a872121a54ac60bb8b46a55f061455a52ad86fe08f22e7c185030635822e6c5cf0ade17323efc3730fde1f7a3e9c8810fa54aae3828aa488070f943088402a553)) (q (ReplayFast.packedGroup 6 0x34162cb93fa954f0e9c6828aa703022ada682cd2d1a0a06046b58cfa9a0b34146b5c34706824faa696c0a9041a504c6828d2d285232241a38341076646cc8f6815b1792334c6bc8d6b0dee362c9308275071a1b8c7ec90c5089e2232a09c18119f60d049fd8075198234a42ce815b25ae14d437b81491f4d4fae03a815b048208ec07194249247248ca09944127d5510e2d5808b02d15106a178d930736162c03a8d7f02b6034c0728cd9072a1bac3a188910f8e51041e8837f077608ec685819b05360b0aa20c313068a0b0414d8d0aa87f08eca12c60f0371248ea09839b286a248c2ca875727ae50c4a1285491426342c6478d911b0e1c3413f80f90e0a057c0a2903e9247504c4919434a87b0b043e388910e85248e1cd8d91124e248c5098d9323664f7c2cb8d7f1ae2016c03d806b02be1b8c2c784a90ce2034c06e873f003222444498821101a21bc22b856309ba14742918d87021a50e45e7943b8c960a443645439869e0542a1bd1d50e7d50d66c6817f142550ce0d582daa8630e6ca05542f80ea47b2a16c6e90e5950ae03a815aa85301d4506542789de1732a12c59524561a14a0d54238b5a15242e4542180f212cc060541f88721212a0ec0410031506e25c85cca83312a48e854178dc61b94668541394922af2a08c895167320942db4a49825605e40bd8b3927d62922a01c58f10794fde16a86f6949329242cb8d2ca7d7363403a93de967305dc5094a49874e4fec4cb8aa7167205dc4fa4997932e05f40bc897a932f29240c18996a7cf16bc55d52ad873e502a90bc3c527cd44f631d8412a20349c437c44ef8b2e13bc1cd93fa8f1b16ac07c84070f1a05a2842c5df0ca5376690b82c09a4346ec41e465ba55a0f42277d08509661224a0184ef0b8a1d5c2e1868d1bca196c6d64c1d8b1e1b8c3a1465b873205840af805b24c2039432d8d21183a30f46298a7b07de1b8c193913d05aa4402690c5910cf2116c89c8893101a115c21c8d7307de36c2277c597096636b49f584b309124214a01839928221a34277815f01ca0f642a7865b06920b549fb86591f4113be6e08d8f1a42373c6ec843907de14842c685a70e0a101c26184ef282e20aa9f5c48909664214a0194111bca3744a01848909660e642d685c90a3a4fbc37193eb2825505e4048453282b016c9ef541187321d4491586ef0de21b6c334868b07f6177c38594110b5a172428e94139b22370c6d68dd1087216341f784511016208427180d302bd50462098d911a46370c6d68dd11bb60fbc38284072265500e25994030b2a1d5c1cf940f8ea248ac9e2c60b278a1a2aa06c82109b1502e1de83d6a80712cca018daca813165c9a55403a8063792a03c0f305dd500e6e18c6719ee10e4a01540585361f62a01c3970cf216442448597073a058402d8457101a224c3728746a7cf025c96553e3869e0f6240dc63303b11eee3dd881aa4fb1dc44485085877642142e2922ea10b0eec9e184b327ce41542e18757236a12241a28343079e4f8c9fd90850a8a35b46b98c3d1b1e05842c886790872016c9fe845aa32f1f8444a50858d1a2a545618a6915c649f453d86e5033a19e48cb90852803184c0da53e3a0aa0f3c2e193fb27c54fce44893e58ee21cca9f1c4b327ce41541a187570d1a3e849f193e528024fcc6c754018cf23e8a9fbd3e327ee19e4371918aa0ab0eec9175013a026059c82a53ff8886160a9fec893101a115a9fdc07502c14fe61088686a7ef35ec3278be0957300bc946465b8cb62ae429c8ad28cb7151432d53f58c161bd42f38686a36b0eec19e91b4a7e7193c5f953f1805a06ca9f7c4b31b594f9e1dd93e727854fb63728fb8a7d719e463353e9839209829f3c3430cb14f966b6864f17a54f8e5c7864f18794f8630481b4a7bf165c90f53dd81162e7a9edc59702c14f66023924ca7af0eec1a283d480774f5c01e803b1dfd4f5e79b80391e0d4f564bf8973011625b29e9c0c7028a4f4601380ea82b305642c151c1807e47029e7c62b03854cc637c86f305464cc29e6c837103a13829e5c0c905594dce0209372a793010c9a2535389ae4d4a41cc773107147d602091f4a78f009c0ab91f324d94f162f386f8a7870e741e853c18fb21e9c11753bf8c0e49ca9dec029036d4ea630a93a8a74300b49d053bb8b6205ca369c6d305594ee602282ff03b94ede016861305ae06e29dac82b09dd4ece01583fca7630eec8fd526580a649929d7c21707114eb62f385d70df14eae2fb861b0d6a4e1c9c953a98062100227fc4ff09f2160a3c0c6150f014e9e3038780a74b00bc975478180561e029d1c457101a20e297ac62525e94e860fd8609273f0b440dc539d856e4e72928c04724a14e762ff81a6a7370a8c18553998c620b8a9cbc1e10cb14e5631f81da991b0fd46468650a72700741109276a72320842b6538f8c2606e29c6c56f0a294e2e2ea924aa713040c06853878f26216c32853858aee171a9c1c7f90eda069a9c0c03d0c564bd207ec4e901f94dfe3009277243a0fda9bec61503714dee1378970a6f30dfc12053778c2a06da9bac793034d1f4607283a30b36057a23ec7d105dd11de23b857308f94dce12f8639247d47d612f91f4a6e30d141e8536f846e4db63319360a6d70eec1e95369818e44329b3c2a305b14d9610a85eca6c7177c343536180a2) (ReplayFast.packedGroup 6 0x36146b78d7d01f219d482e4c398766335460b8c09187230ec61a86e901f219c482e4cd5851219cc1e587e52376505c3a04c3d833e2d343e48c23024e0ecc1898155239230f466a8d8f1a0e1cd414d94a31ada12cc03b92d5029241b2695c07702b93306144828f170d308e6118cc119f60a6c1db8d2f1a6219cc39a83970b2e0c4c0aa86e524ea222c4488893102e1f643e3886f23ae081c104821b05824b5463a80d30912057c36283750d26099c04194451a5616b4a53c75b0b9152962d685490b8d528e372867928d6223444588910fb21f1c10d4d7d8dca1ba46be50038116400a3e1c7cf0f85524e2ca94928f931f246c854a1877a098aa1ac63d03b1503e02d815a9763162c41e4899841209c444c47c9969a2ec43e4943499170ef48fe4a078932281a3e4c19f191631041ce859727be057c0728cd91afe016c06989231a160a6c1c9831b0dd20b043e487c70f5a224460e8d930eae5274a078669077a51b4647549f873e1d5c9eb540f8eae52741ea940f029211b42e6549d873e48aa5e6c64b17992ec66458b4d033e2ec4620548d87320d2c1ea4cd38082075a5d8c39d1762502c66993e30cb202945e7864b2335334e6698c8ea91308240458254a8ef1b8c26189ed93da2242669c6991aed2ec65d887571b2619cc5d887571b260e745d8875728e2165c9ef868d02be034ca444c898cea35ba5d8c39d1761321e3ac83d897633104a468bb128e235c25e2ca0b0e652ec65d88bc50b3a057c0728cd8978b2f1402d8d93072e164422d8893112a1eb4412946d191251dc6689495190d3226644949519a551de2d284a528ed2f160ad816101ca161466b8cd119a60e5c60e85a5094a14d4a084bb1888a0abc5e291ed02b61a3437b80d301c62ec4a4e8d7d190e1b9413990f2a93b0abc37b84450d1a527a5e2c2af088a016c0378bc501a6057c2ce868d0dee5274a4fc6e92935527615786f71afa1b94a4dc75923492f161c98bb1293651b43d587af0f8e20946bf8273088a16343748bc7178a0d3c1ec89230eb2527418d8d0aa93b42cc3a490b6978f0e4c0ce833105892ec61578445253a248c189834f0cb206cc90c8bc9178e16243748bc5176221125e2cbc9178a1694a3b4bb187261ea43e282c106d60a6c5d8549b9912321c2d284a50b1214d437485b7108a202440f84570ac651baa4cc0e502b5525e04587bb84aa1eec2425495877a47eaa07c757281d524e3ab922a9917067c5a68d91157a05dc0bd8c8aa92316443a2548f84124f0290cc2852431322e6458a1318825236a38948b8cea35c2645cd8d14260e742cb815f01a64f7ca388c4119161a34a448d9299171d5ca058c8b1aee029464780b70d32022c1398ffaa913016c6208d71072e16443a288930f5a51b4647948b077a52241e8548b8cb22f3c142864b21cd522618983430692342c4528cd8a90f0bfc022923ca8fb016ca3e5461808a075a18bc39305360c5c0ce82bd28c208caa42d07521ea520e30781b4a9031cd46c9478f8f1e1ee2a3fc4570abe16da1b5c285033a08ac1b582bea8fb034c0ad547b873a0f52a3cc58728ef14d42db5475836a51ce309860f0ea951c603b92208acf0b043e187cb0fb220642b384dca8df14d426e546d841209cc117546b8cf216443a35469875648aaa33c59108b551963749463871e4ba43f283cb06d20d9c11782c128c31f1c3d552e98f521f14974421b86d6086c15f545f871e0a2444383691119516e1e583670581515606984daa89310e422b54478986148c27953718b5a172a974c22f06d60b026c5c60b2611322e2e585cd149316b42a74a0b8eea22124f6c82109b9265e0e992c6833f067c5a6492387764dc2452c6e5288d22861a183d0913f192c36447dd85360c6ca1e419f9246067c69940718966164c2e3406780e2019a3b5c329051e0f2a397c1ab05b1019e03380188c8b148c37b9116853f1834200429d8fba22520cfc17d14920e9c8d98d6b1a0a165c4cb88a1114a28140af945b2892034c504838d0b1a1ba40cf89ed05360c546c582c101da04343e18a0b0f9e06863828840833f05f45248d6b1a0a265ca2d83a70b2e057c50486e9236628142c688a1114a5124019838d01a6228c44f81550216362c1b6829f053a322c28e8549141616a4261832d09ba2074413881f106e1dd443e843d08760b140cd819f135a073c18682010dfa1904397419f83c2067c0d0876b0ba618643228f6b25d23d92645cc8b132d50a68f287429b1705441c6851d0a92282c26186e9065a13741608775104d35ae0c08d8c954f073c1834a4994920c4c5538d6b030205f4a2a9429156e0e9c0b091ed02b635e42c28d8b01a60394669945d85361baca1e545b874e34142cb815f01ca2772a2cc67128af0f2c3bb8744a8ab34146b5817d1425514e2ca8750a8a3465c228544f88721142a26c64b0e61512e2cb9448a3af14742a48d2b1a5216a407c870523ad512691d815f004e01ac06e8018a88f0a6ca1ec395287951161db85a901f21c140b482ef0fa61e2aa20c5490b99504e2cb815e954f248c6998aa70626265c1d9818102fa28344f683a72366165c50483470682057c4d689dd02920e3437491c9051e192c1e587e70ee21ccc2918a0b0b5a12e42e34fd9891e46b2682c3a71a092a9e1d38923149234145534d6b924634ca696c7ed1109))) (q (q (ReplayFast.packedGroup 6 0x545e0b891df024906de01681b6aa2b21bc3f455138ce63112a88c59b0746212c0af883f0d22543e0708018aa1b0a341438b8caa1710fc2208216aa0b057ca828160a6cb47cc9b28388aa130ecc1d78b32aa0f01040ee5505804e0202a81c16102be009c95c42a7854e0e22387c5d90baa1c3aa80c17102e600fc05054ff802e0492a7ec28d04f62e72a7dc46d097553e625d92c121b90b1e1638388a9ef017c2489448a9df19e4a7754f5874e01fc12054f387860e22a78c7ad0c89475633884a923aa52463389490a9df017c11754ed8fc21ebaa75c3a302bd53a6106823c8f1b0edc3c6545f8ce6517aa37c58728dd086e1c9821a8d23002c34851c98c224722a61c5ff298535be1ca8d6ea9cf025405f46f1891a1bc21b5c33106d550ce1d09432a75707c49d5537f804a4dfa17bc0cd05ed4d4601b9350a79f00f49e7535380464d4aa43c143290d51ae1cb946aa7f70e9c9fd52e387ce4b8aa72c3bf259522361c8888ca537479493a469f89021ac4311824b0cba1a7a369d29b0e2a1c7438d911685e7183c17942cb85961b4aa71c61129994dde0189376a9270e7ca494d318b3a34c2947c031251d53861df91d2a9bf0584a328080a58f072496351c987f6166c8e4544b874e512aa6ec075113d536e13e927ea7d30f049f454d9820e0f0c18354d782e6049aa6ac38306ee06ac11e541d84c6099c027941ca9a70e4460e4feb89ce3faaa68c59b02c11d4e342875285e700a411c81ba85e30bcc1b382f0a99f077c0b8482f8b4e130c41784f08da7032436954cd805e0ffaa65c0250c020fdaa64cec91d9607ac76b4d818a8a150c2988d80a98f140c38652f18c164bc2a62c5c50eb1530e15d81a6a95b1834a5654c1855e1bdaa5fc4690d0d52f601f80a6a97717d421691aea973009430092768ef711b425c43f58bea0fd22e8c46910c90236014808c83871acc6b940f58c9e049a046c60f047206da003c18d0ef61a9c0e181c1011a174407a8006a96f152420954b58012029a9cac04927291efe3d687e8852f1efc14b479d84921e7497a54b38856049a6b7c0d71add42160fd865893af275c84289bf04e627fa842c26f04fa27224ebc9b9210a275a91cd2390d11421614489ce8ef3180c842868a80c71de403154b18d524bd216bc02d05ad52be12287c1052952b623483faa95718dc92352918cbe4a42a54c3010e1552662ef868aa903183423483fe90bf217c3fb83f48f7f1e4c3df5469889e31229c3c5e30bd21a8242ac1f1270e21523e9c7d30fcd51968f68027182d30de089811900310b5e16b8c36a88b084c133542d87ca0fa423946f18b125122377c6ef0de217b29fec3c30b62046c0b852e98b42356a8fbc5e10baa1be28f7c3c3020e05b28ebc5b1021205ba417c4830ee620ba8e9c5b1021205c28e6c3c3022e05b28e4c611274a1004887c07d02c508ce2be85790a2908b611983610459363e2d28b469b0b10747af4d7b88563ed24e0c88d04420b120e7c1cf0619049e5a689c102f2049c55e429d8e6a0a726b7c58f0dd61d1c9428d089ad719842214d3187561d42684c4c30a4a13723e4c59127fa51aa093c7c9169a049c6b58d329a0f1674a344cd58fca0f2a60bc59d182d330619694648c8b0e3c13786449913010c28d4c378c2606ea5c3c59d170d30260e581fc84d30d1c0e781fc84cb09a41bf8264913f0e8ca4c445b8b12504422d4645841208ba223c285113d049e3e481271a65067e2618836824f2d340be8a13033e2d342cb8c09294a05f461c81551912310466c8d87071e16a40938c17186e034c6b88d7f0b1a1ba4261852309ba2074413877505820db441b84391aed049e2cb8c09294a361c61c8cd9024e32246c986e5088e19146bf4447833e049c5a68c09187233646c986e52902165ca528d870b5231041c78c8902aa14746bf86f70b1e130c60e910f1116224441b88210182136403b84471ae1322661c91ee981335dc2448b4d076630e40cf91f70966310466c8d91181235c41c7832d0cea0f2c21c888d0fca364c40491ed00b635fc2c68456853b0a743a24c3f889e440a267c4cf106d30f630481ba98770cb4a164127824e30e62cb91ca970f039460b41278f922d340cf812718722e1c6208d710cea364261ccd3302fa30de5098c2380ee47b25c3cb871a65305e1d5815e970f165466c8b87181336441448c40970f0e341d9831318820eac8f6815f0796016c6bf80d30fca1ba49744a11875647b42368752824f1f240938d3293831f24699436b8dca0e5c33987411122224c3e387ad06d5049e60b83470626067c09389c11b26067c6208b4d076628441e58281179d28463f291bb183a35ea4e0c19f169a05f41d98c17068e0c4c3e48cc1024e27045e68a1119ae30fc1e587e90fce21bc3b88b8725aa14746be8732970f12242598c890d912706660812707961f943f391bb0ee2308c5c38c091382192c41e86e50e66164428e8c3509664b52611c12719a9305e3e48b4d033e308c1d9817d024e30f460b91cd13ba27048e98a10982f049c1d98597062630e496a848909661a346c98c3b182e302461a8c3705361b943388591087249d4a1e889301a620340ae805b08ad30ee24482890ce60f2c3f287e9237621bc3a086c90e42438261cc1270b2e0c4c2a48149028e1bdc0ae80770d1a30e466b8c3f1a12) (ReplayFast.packedGroup 6 0xa2c1598ae1170e33cc1c991ed00b6305c0698d070cd234c436d83ab27ae4d7c68f8b7b05360c5c0aa95e917e2322c659820928da02149e087a70f5615843c491c30f8e05a412782e705810ace0c181771ac20acc5bd41999bc202a46f1948d1ac2060c0be839105262b845bd8199236636ac6e684a90b2219c4a0c954b19660f148e98dbf0976375c21c85a71d16130c14e4199a91a35840be8b7b03062b846f082931bc6258c63186730cbe36fca7b8dab0fa233cca4281992b86223232fcde31bc2318c3398cb321ea197caa590faa91b378c6f0948d236636ac25485910ce2581cabf93e317e21cfc8de943aa91b0e746f18de118c60a2c33996071b9a163cabf94ef041232cc1de8c8b291a2fc41b58cf2aaff1b8c6e654ef9bc653bcabf9582ac0f2b840bb9605a6be2dea34ac2930d2957ceb0083c52be60b2c0b683890426090ab00cc1701ba57cc8f754d983ae01140a54199a3de0664a6c55f58b36038cafa52c782024b1a0ccc1992c01580e1c8831528061dde3bb927eac030ddc154884b2a35548e2d89522a90b33cc5f88c63033a3784a428de2abff2fb40ce8c5e8fbf1b8c673421d8726087415b82b10fbd52163399484abfb016c8f647418ce61d0284dc24d213557ee1c682c0abf319cc44655f7805a08eaafac07d02b957cea32951aabe30e443a245ff8bfe49daa22d1ed28ca537c95c9444abdf00ac95c55ed9e9e3d442138f4aa50718ec94155eb902e13c2220c579088157a61db8d1eabcf08241c98764a6bf0e749af47418dca1d023a3c3950e8d579630782048a03178428055e38f8a0b02af0c00b002e03aa954cc1728ca03aa159c3ab26bd08ae3d48765056608aa32fd2150cbe4aa2ad1d17727ea45f2a89d209268536a6a898da918c219d46ef5513ab4619c4a8955a3ab46317a3a9c3a90ea5577e1d48388a9b307241a394d8abbb184437c55db8476197caecc60f0d0d1a5e34b86430d8d575e38285230e59575600b8013014121863d28860aba71ba46e55405876a5012ae8c64103fd1b6636c84c9055956eeae895bb19915746196831b1a010afe14d82beab9f0724ae6c3c12421572e375858f01ae50f2ae4c759286122861dd88a0ab8f0e54a4855bdab7a32ca8fec3bf23f95716154830aab870ebc68f46e7877a22821e9c3bb06860f4a370c6e10dce174aae0c6e9058156fe31885ecab7b552c6f04c3b8a4630eaaddc3211979046e1e1811aab730ec46b046cf8d9e47dc38552c785524b1a3efc7df112e1d0291cc60b2471095e10691f1047a00a430481b884a7095c1b48252ab6f181432a85e10de956d6304823ea6fb00c49be55678c0a1bd2aa9c241047a4e3e014938e973b554cab38b9cab670e94ab683d4ab63347cad7c7051bad56b638290e4aa8f2b44aa38080ab570e3c1174d7984ce098c02092a095a30044004808085b30e8c07282d9113d2ade55b85450a7a35e255bcad10a722adaad4c455232e519aad3c5e10ca92a86ad38aa11a01569e6b0831f15c148f691e815eab4b0e6494e55a38cf2369aad0c55709e5567e109806d25b5087e10f8740910b1f5c442559d85062efa0cbc197032a098a833c397051619cc44392d90e813f4e8599067044e3f4aacdc1cd04c94c0e39d9302ab33180c32a95978bbe1a22acac11702220062ac9d593008a0982153c739054d564e13382610c720772ac8c0090141563e68f8bf1037e32caab6d56d1a6156361df952a8dbb1b743b3510f8b360e8c887558b8d9e483437954078e0a501aa87c4c90b0506be1d180e9035d0b761d1859b0fa2212c34882dca77b1b8cac142ddaa1e53aa16cc2dd277a0b62ac4c88b18390b7616c861305b9561e0238124ab0b202440f84530ac61362ac1c397045e4b643a34aa787862a9aa79c2a329e553bea778de2ab030e5c60e557f80b64882abec05f0cf208b2a77d4ef1b5555ee33a87550b3236aaabcc56309e555de1df8172a9df0e5ca3592d929dd046e2d8811b02e955d638284c30a4603e427955738c7a1c2aab8c3bf23f555be7998f1903e63cf2ab6c2d5182d55a62ce8c1705aa1d52a93d5691ea1265e0858996955f549c5df833b155d53f6a7e8bbf04ee31faab5c64b21dd55a678d81e71e6106c61d081b12a81559e13b8291195d55962bc806b00b1558e0f48f34aa0f4ee4a83816caac310847c1555f85460c1aaaec4a908ad556e0b8803f02e555661d080e900f6056aaabd2bb02d95556942873e9beb37cc6fa81f51bfd554e13f827717d955460df83252121553e3179304aa9b18bc385554b8d3236faaa4c7230d8d551e0068124aa8b0ef48db5543a1c6437c35690e0954f045c553554180f608eaa1ad4352462075c0228516aa7f04640b7553d87221d0aa9dc1ab047d53e6334822e87b7476c1ed41af835e0b62858c6690e9208ac0cd82da8d2b02a4a7c420b84161a5412a481b903642c2a9cc14702e154de32486c8aa6b490c28b553389460fbc22a4243820a090aa98c673041208aaa97c497080e120aa8dc09b2a3553dea33919729ed443e074910eaa5b066c16c552b82e6013ca80552981c203a400c4aa186720c845504bb3866e0c845d95527866e0ce453354f78b2219e4a7b552587620ecc58c5523986e05c2a90c05b0c8911062209500aa3f0c84599551d87060de49b2551b81320062a8cc0df0031)) (q (ReplayFast.packedGroup 6 0x9063c09481048153163048652861359aca628dff0c12194c6f88df3070e0e041c2862f0c5a0c2470382632cce380aadfc73b0e720f9cadf566f818e05140924e718e7616042bd85751ce239941f39282acdb18c410154c5acca398272ec737298a3972b35c641040559a639d9298accf0ba41248c72accb0dec1c087372cc70f443ad554d8e725532733ce671cd210ac73d487790ee1e8a733c42d085e399a72bce890e3a395a757ce610e3a3abab30d661084a10ac73256619ce61084733565f8c760b8ab2ec57b0702594272ec71d0e36396271fc73b1c7e395499692991cb938fe1f3873b0b021ce42bd8575032638fc94185ed0c6e597438e8e70acbb4cb438e8ea8a2273a849968e6c9c7f183c30991130c421c8c71f5113a2261c8c752565b8c56078c9a886a9297159061cf9640acb3088c93b56578022110a7e8c2231fa159562df84fe9473595451c86791431595633a86731435594e1ce815aaca305c4093498b8b5e0efc0b841a98c0206a23efc98b0fbe26ca9c7c2d3271d07a687e81e92155593e7c88fab083e3e0294bc07708ed21c6315929690bf113c00f885f10e14876012921cac9b188c3b3564b9ec604d478155ff833228d2677d5ff19dd59267a4841f1e95591e62986791b3d5916b228a0f093e2862b22c4ad094e35b20d4c1a907f1281625584b11409590e03c823ea73b00949ce921da43a0fe25c8c6751721548e1df9522a5370e341448673253559063ab8750ac7f165c0b1563d873e1d5c1eb55918696321aa9ec87f2a7955d629a86e30b221cd426185a128f2210c422881f237613643a1873f06c6112441b54c390de2122a51c2890795507618a83caa7d718c420949eda8061bac4f652c78b5255d284ac3b72129428e1a392c680430084a614197872e528a01ac1972839001e01a8006853b0e4414e5093874e4faa5dbcbb71e9d40567ba842b1f413fc68498ff1202a09247fb5093a146564484941f5872e1d0a0f7c1f503de3c9a4fac0df13e9558eab18f5cac7716942d08b74ac7302b476f56378b4a2692b1ad467137d58ce0239234ac2f18fc2f6497bac2e25ea182c3050a2158c67ae84211ebd586e7ba961b1f4158be7a88f4908423d2ab16c3a50ea958ae1388c32ac5309ec1438c0485b70df41ba82daac4f03940a95625802e0034040562383c63ce2a12c59d0ea925eea12897aac4354a40af55f3a56a57cab0fc3eb0bd6178c385851aac3b3dd4b0dc4211f0958662c485871a6d585e2a085331301585650e849f142527d626489f4ac2716242c38a14a9bf16748f6804f29bd5846302860905b50dce1b983fcaad30e94ab4560f86921d72b06c58b0b0e354ab05c70520ad582640c87eaac0f14a429a8b66ac0b1dc4398556f934a54660bd8988925f16242c3892ea71314a429a8dc68ddf0e94377875486e70e8c074802b02b502ce1b980b3016a3aca95ad2b503d607d479952b59e7a07a47b24c75816a3e4a5dbcf3b03c63c925ccd2b50a2101ce039801893eb0a949c449d18b16162450d409d8016002404e49ad935a2744146827718e927464fa827513a126b64d68b9904f62edaa77c6e30f9141e60139518a0cb09d4a9350638c1a0fea4dcc9b929dd0b362a185290a6a2b3a163c2cd058d07b652e832114bd07960f281ed20c6079cab741ed83ca07b4ab741e5a0ca3d940f2956ea0cb419483c52159f423c940f38f3aa0d741ac90a55f39e623d440f68f469a9b14a429a8d4caba7178426653178c124c5aae1c03f0082557aadcc58b0b122d5a6d0c27118f926a64d48da0a91b162c2c48d3e941314d429f8a08a42b2bf4587827113293686a4692151b422e12a46cbf9172e0a0c4e750a38496091c85149a9a91a26a2ac8c24d21c555fe2f085d50de555062a18535149d54de29a8b6ca9a301dca6854ff84121b8c33c9582a9df2bb4587826d15f941ae8358af904f62632835c26f050e263a7ebcfd7044e41aa4c5c98b135605fc576498b830206244c54d298a7e14d46944da184da09c44d54aeb8b1616242c38da095d316cc5298aeb15d14f062b880d095d705ec0c3899495d325b40c08978937326e4575826f15d126e613a828115f126a69e089b9050226a2a46c28704f60a345c154858a861cc2a12c5371411506600894fe8f9319e41cb87c8a78309bc13a89a6a42b09dc13689bea12b16a407c8168a0eb1284a9b4e8b8bd6176c37c47c38f860b02128c26d04a1362e6988d8b1a0d3946120802d2849094610482509c9f56bc8764bbf868a0f625cec3bb07ad257e08581d306191f7e5df817d15e11eae96f93f102b50bd61c482f504c10f6e2ce83da8ea7180c90a46d78c261bd234ac6952ba633c234ac6e50fbd197e0d695408ac301ec071815a86e73aec0588f4c862f3d840598eb48567002cac8409f8016002404f42b1802e004c04e424f8dae0ab20ecc31b225106666f08199049e1d4c0ec86951ac107660cc83ab049e0ac45708b871a0e34c43058de127ae50c49f18d1f19662e745f891f7037e192c0ec865521290ac60c181772c0a3582127c199182e519469883ab0e6e257c4b18de118c60a2c1598ae101ba093c6b0817d16f657cc6b08c63170e33cc1c98c171a620b5c8f6805b01a6341c33486db1bc232ccadc820928da1eb41c994631ca2393c83a82b106e5093e63181991bc2) (q (ReplayFast.packedGroup 6 0x3624b0e86531f4136262ed85e307ce37ac20f8d889bd7176c2f183e51eea0f9c7b884270ca63dda6ccc42d1f0d362621686531f0d35b61e281729ad3164ca164d0988fe2522433c03d0492219c97a47658bc6176c329418f831e06443b24cd184f247a25e4d1370b8a451a495c5c10b76476a438c39907ad217e42f892b094a250a42fc48d093224d242cd5631e911fee26b83f88f674394276903685f70bec99f47458baa526236ec39d28151b5e2d785c88d9b3d3c33dc0ab1da919461cb86730b161d1231ac64f0c922bca30fc4a5093235a2309c3d907a20e7c3ac45198a322fb43248bc88a33192c3278d8887ef00941fb43f58b2a5902120c7b30b91007e9d4801e8387390c72684e71c89063601f92a080631abc33d401f831a00c40c68df9003e1224a4081c30c6a38020e1c1c307ce1cec39c81931bfe380c31b85ed0c26381438a87211c0e0c246fe41c39be6007c6fb844b1bfe1abc3498489290209041c383810ca232545e981c304c637d402193070dae37a470341c397a61a4c1c3838104ce4e5464a824b0c3d007e0c6801f1bfe00c69958df8803f007c39d83f52532380a00fcdf31bee070c1fa801f0be200c4120885f0dba379c9c78e050a321fcc42d932d061e1c547468e068a3300c412093531bd64e7c36685190e2a000470391af245237c236ec6412ccd19461228249272a37c21fac18d1bf1007e0c68df9265637fc39d9299003e490c6f9830f83d637c200fc01f031a064c736860f1caa39c200fc3e700621cec2c0857b0aea064c00f830f22264cb43078651250638fc75486d71bd90c3e1f3873b0b0215ec2ba81931c92183c9418e4d1cba394c38d93b6803f00c4120885b0fe60c3c724808d1c16007c1fa84450c690c3e42c86a710b61fcc1f3803104821cec2c0857b0aea064c36e8ea1011a183c70686512506007c71e8ea9061e389420a8e8f0fde146470e46dd8062090435a8bca83870634739932b1cfa070c0c68e73265639f41f3873b0b0215ec2ba81930c264a0c36b8e5683873a1c38a87211d120c2473d418d838606346fd46398e764a7a0e1c73b03864a7c0e18df70dba112c0c694810c6a18e474a46dd831a520401886350dba3a5472386bd1ad91b760e186398dba1cec1c383810d42029431c82608dbb09048fa8df11d5e07ac6f9461f9c2a38440f58e0e8387070c0c68df7290218d4750844b1c96185635e8dac83870634a408df70c2a11fc018861f0c6a070c74a46358e761cdcaec461588fe1cec39c81930c1218544a485ec8c2b182423f873b0e6e18cc343861f070e0e0413186148c3f112c3578d988c2b38ec72486b7049232720e3c4c3272234220c6d6170c2a39ac0e380310e6e3a9c74c8d7d0e4a134c38b8cd11cb63a6c168818d1c3518560e387211d4e3812205c4e71c81071e30f81c7081618543918e588c2b102c0e3861f0c6a187c30a46358e463982205d6171bfd071e734966a831b39ac2fe8e8d1c7200f4315818d07be1cdc26b93530fe21a9c3fd8e1910e2102c31a84e51d2e1c3417281c70d361b746e94e8d8e7218f4a54461f8c3e39a6adf8e089c331ce4384870b09ca0c044388e388c3f3a74b0b84050062090439c857b0afe3a347348e930c3e1b5c74891e11c324e7c2ea8709254a1c2a8f0c4050e7215fc2bd91e11c6e00f49a984d70fe21a9c3fd840b10e2139492e870d1d1e0b940e386991ba159ae7488ea78c263a9ab33cdf51d5f00c41208bce9d3b599c74e8eaf276f1c54adf966a9d5f3974b334e9dac2e3a7437e93b70dae3aba9cfc02d273d59ae36b8e90accf585c74695bf1d39397637e8e5d1d5d4ede74e87151d593a9e39c87370de5387675393b71c3959966bb86991b21585e1208658ac1f37ec20e8df6ab7f1714a5f40318482196401854bf8e6e1d62a40c2410b0215d423a808d08e500c60188dfea51737e42108df6972b4a2c6fd4031972a4a2ca408421006237daa40cb951bf14e2e35b824908fe32729bbc2e707922eba737c249173d395638e87151caa1b5c7374ded8e2a3a9a5cacb95275237da018c0311bf537a638a8e04806309040189376972b52fc0c98de90ca210b46f887390e760f9c2f686370af615d42c092831c0e37f41208381070a10546f6831105da380c6f883870702098c6f981eb172937a6a5f842d0d9b184c30785d50bea0f74171938b0066011c0248ded1be237f47008e051bd21884a408e030cba093436683091c0d1b360c686cd05da174c3d281c6a97f37fc995c1930c1256fa5cac24917294b9e1268c728ca31cec39c83e72c2d090612081f72cca382230ac37b070217141e887108be71ce49954241848237c2184c7392ce5090612088590d4e0c246f9966703c21b5c70287150e42381c6fe85f305ca0c0c9738dec8be71ce4a6392071bf24e047014241861237ccb33862103c21cec2c0857b0aea1cdc0c9966b1bee0f9430a94bf0dae38142f987150e4219447038dfd1c124a0c9458dfb0b8a583c12054bf8e761cdc35f86bb1bf652fc700566b861237ccb33966b1c0a1c846fe87390e2a381c7049671084237e4b39c63b0a061c22b38c1e10e721cdc9968e030eb60d0c903566b8dae0c22120d28f006300c41c3837b04811b5e39c873705a61b5ab33c30903f637faa40c73b070e0e0431b86a5a7921a923c0c6b10f39) (ReplayFast.packedGroup 6 0xc26704830908e637e4adf84271bf911ce6f983f7061e003c2c043f79be63a349218e0708e6007c6f7857b07025944a6b82ff26e6380c35a93ab1bce17b41fb88891bed17b600f838706f608f430b8c4088e74a2c2398de88b03007c90044738e721cdc30886f2861337cc1848473001e17b42c08dff172a31022c0c4730e761cdc2c086168bdb0c2400785ed0bf2185e00f8def044638022fccdfb1bfe007c2398def03e21afc5c785f5a48607fa2f6c4730e761cdc2c0c60d0d1111ce00f838706f608ec4448e9a8613003c6ff83091bf50fde1fb8e028613003c1848df708561afc39d847307ee278c70143f7803e37bc0f880250bea1cec39b861b265a323442d84450fe61e4c1fb94b9034e0864347860b0dd23812239c42b003e07fc2398e2903e22f3a239c42b0d7e07ac5e543099bee003c2f685750b0211cc00f838706f608f430b85f90c3a18841848619089630d41118e311d1a38a230cce891d1a38d2184c42b2cc2399c1848e888c2f007c1c3837b047a003c71686391cf917e62fc842b1bf517e600f8def0d7617e4012822310a917b600f87371d0238bc74a86bf004a18040f8842b0bda185c953885b0f2653040d346178c3a18847dd8e8d1c7517b61f28e95003e1cec39c86171d4a242c30c86210bda065471d490b803e38bc3008025254e216c3f9879307ee1a9637481a6801f4c7c00f873b070e0dec1c0800f0c621a949cc865304d6180c11e8df3003e37c46f78e0312163802352c6310d49242e11182490d62300a31cc223089631220e1c2230f01003e704800f2b7e37e41c383810c72098c6fd8df11be64e2c701400f8e764a7c704800f1bf215ec1c38e030702098c2bf85111202070c205cdb9195a1a646ed41c38386101c64f8249081638da480d665191d003e00f83870b020dec2bd85750afe18bcaa689010606144cadf800f1c5638cc739890b26b24c2c239823d1cea390c732844b0446078c5c4490b8e6e0d0c3ad400f87ca56fcaa683030c5e1cec39c965d2c1e181c2f6800f0801240639c88f78c5e1c2246acd7d282e335a45bc0cb23be01ce1ba815e80d30f94034807290bf0f94037926c8ed73bac0968f028e5f1cbc52f832d14b51cbe19983391749187e44495dd0ea917ae2f5861f17be14ac5ee461f8a6e14945f345eb94c6299c28f8a648bc70f94307929087d7111424f848d0c3e35ca1f4c0e50e5d0f9e1c6876a87cb0f9c2f185eb10be38f42a4859718723a2c38483e527ce16bc1f5890b23b623dc75543e5923223540be885f024e0f9c61c8e8b1c7a0f9445b895512020fa4374893b12922f2242fc91912c6060446a83e71d0e256442f851f12a9217e6c483e9125e3a9c42f85b7108a46ec40f891907ce255448684c3170e305c48080d30dd251ba6c4c919031222da524d455182d25ae410880a9257025c1e29236921b2554a69896a917316c447e43e79172258c71e83e70e6e392c49585b914910f9e45c896307ce38f42a785ad12190f9e1f3875a921b165c72048b98b6636241f3890d030e22e2524ce3d0b2a29242e5491987ce246274cc56f2a011a1e1dd86869d230cf48884d698c9643b2684d001213643ea4a1c3bd242109367ff9099049a43e2493c07504751a1e19e939a8bd31d649af43e78bd21a1c1f348e18b161d9641e852928210f9e1f384bc8d0f51c42f483e7096917a649387651d220f9c4b184930956250a2edc39d12450f9e9c385e90bb60f9c71e8e990eae17042dd85c50d0e1a246b488e123b639d47508d091d011a1e1cd8e3d1d3216ec2e087570bd2176c88991b30d0d444e8ed8e9b870e3a6a74cc5971d3142762128f70a0d305241ec4e999c7a178c2ed86531c8216e42d78e99024d23a64748686a06f3c8cb118f4c9fc7163c26180d713d93a661f28e989fab078c0f88f3c929324ec493848b12912f261f78bc89d5f0d148ff4ea986fa47ea753c5a3129139761cc8e5c9adb0e6c8fe4c8d8bea00940f88c8c91fb025c6b6471d8e3a23f48d08719224523f638a872322551c7689491a90e3a467a47bc8f711f93a761a793c29217242c38289589d37007c11e4e999d2235ee6bd8f809d2f007c1c3837b04793a4e1c8949087d301dc8f683e8940b59142528a049d230f947488f9508423dca748c3e707ca44b4ab091489d1f20344244d898aa63622690c5b71a4221121eac33d07a93a1e1f385b102124ff4b0f4e7b8dd24762738d6311ec939b6247944887d317a42ed83e907ca166c03b847b27f61a22735c2792a4d39a6325911c9cc30d241ec41638756058a72ec33d26d534ae2cd8d2a9cb71b8c7294e598ec2066272bc325037e427272ac34b07b1394e1c894289c9b0e548f294029c971cdc2ce91da9c935354a1948f78dc623da723c2a3067a0eec1834e45891a116a720ce0923b523de37288f69c1721142db43eb8b2a1cdc1f483eb1c1524d67a980b11d8123a68d9868891c325ac47089350cf223a2470c6710ce623823d9c7b3219138fe2d685129c7b36244934e39877e4eea712d0cd20d2089c7ea4e1d81123fea70dc3bd251138662d78e158b2e1722708c5fb2cb1383e11194b89c1b088cb2d425f84be0282705c5af0b0537d61e291d290cf188c4334ded8ade057a6f5c2211fc5254620f84271eed06a601281a891fb254437488fc9b130f941f385e30bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x14e421888011012207c22884d90cd21b6c753532d88a225ac26c52a787ba0f84953532b8c9210c298fc4a10952228a98bc92109420f741f0845108a619d402d923b11d54c2e29c88ca9e673ccc1fe53078942123c48e483184fa0e4424793068fd720c43f553078d324742953c3910b224a9a980c597074e48ec0c9815ea5f70d7c32b52a78ce25144a48529f8fb620ac2785291a8ce19e4449880d08b14a2e60988d2a51316bc2cb85caa507165c2e3526d92a648de39a83dd07c60f842c786e327990a76338829ca45320dcac4520187be0f842418087116947ce2d58946a3d30f741f186e30b1e4a1ca6951e18b1e47828f2c6e30b1e13628f0c3dd07c60f8439a86e30adb50342b651df87324a4a26fc4df0aae138a08dc11b0e11476e151833f035e2a9c00c51c188ba4cd488647db87c20f8c3ed51bf87561674a2251af86420c9c18d8a8aa29316543aa513790be4d5402c512d81ba217a313c03d083e189c97d94caa23b16bc48c8170a2270e3ca5150af804a42ba888c5a516dd22de45b8582a1670eaca6f504189d6139c8205043812e09925eed041208e139c82141c1848e00dc0e0419383262f72646c1931919278e0c989e29b13064c6c44c0b8326302a704c1931c11304e0c98c1290bf064c42f4069832601a21f2c19307c925560c98954924f064c49346ef83261bba49dc193127524be0c9892e87b7064c1ed491983262462121c193048524360c9890c85bb064c16e490b8326242a42dc19310b518e60c9863880cf064c033468f83261a3a00cc193003142bea658601270500e601c9300a14f056c0ae8375213715bc0b84d218b1614fc2d184931a4142662cb94a4a1273ca47d681e71e7d42461d286f8a1170e8ca68507b8ce6018e24c858b237d013602680629af735ec7cf50798b165044a015073866e396a815d2670b0540861e285af2a723862806c891112e1f1c3f6945a9bb30cb41c8888d24ea0d9c6ec4fff865a394a182d319060937b66f681709fe7490c1014fdd8bce1a2a14bce1104460a5a799c00924993aae33c95a890ff162c372887f10793a9e1d594249d430d143864bc982de05b42b78bc89d37003400481249d2b53748494a5b8a3e296a3fdc0230ff538a621595608bbb09cc2ee4b959c522e52748c3bb1d210e1e1bf838692b311944ac422b872608aa10ec22704393906aad9516832f1cd40cb43db8e6e0f6a17ac3c105e9242e3e8890a92935064aa34927874625223a0c3930e81235e14495f88e77180caf24657864e501a2f2c5a72a5d17761cb9530858f007c1634387870e1cea175ce412042091c85341e38e6e577a0cac3a7124d018e00e806324ed064e0f185e50bba06540c982eb11ad078e0f0865703c606540c9952683c717940f085dd0caa064c74a81e31c793a560c981951e3206547ea4e8d9e3a078c7994e8b894a51e2744c315053657ea743d0f9216a43dc38b814921c53a0616a83549cfb022c34c848f201939d62d781709ce7163c37185232a7939be14d95ca9ccf14c4382872c9ccb16b428a42eb8ca607fa0b1c59d02c50ba673282eb05d240c2175c2ed05d64242732d0b905d640fa725c26d1c8706748394e418d26342412582491fe5195e2f285dd0cad38f60f58f269c6f3cb471b8f569c7741ec85982211fb938de0f18f429c6b04e47714e339c6604ec09f8eea9c673d8c09c8ef29c6338c4779812d1e1538c609d81351dc50da644988970f5a1fb4ad58369079538be1bd815e9c5b06748454e2b82aa16ac21c93a29c531cdc1d591f29c130f041068267074e0e2415482ab0bc601ac03d80189c0f123ca0f4e03835a07f2507c631265d281e51c8a07141d28e62568a238956124c51149c99472270c4e48671139537fe6ff84b1093225fa6ffc98509362b2a6fec4b109362d826fdc9511ee137e61df963c876f03e418d8705076e42ba646c011001232326fbc68529e937ce39a858f0fb537c6229856309b527b62d789ec9bdf0f149654de9878a025c0b64de7818e057a6c4c3c5181535f629c83ef0b1a138a66ec26f24fd335e06994ea991b16bc121809302dd30dea01922728f1304e1ce859727b6304c0af4c358dd21372609c98b17ba53922f1c20d04c247c42f1823a907f16bc41f4c0b8b5e4b2c1f2817097cf1b94196953c8f1720843c542eb85d60b9c84c42e9a07e0ba4815425f8082097a5eec04f004e0f925e5c17317930dd40b04b958b2a16bc1d5815f27b651949658171009e0f92533c0432499298eb1c8f9c94b7130c2d084f093db164c25985ca93c70404085806892c700ac44483ff0c221d524acc66100a6110a1f2c3e5238125561f2952292930f94b1046ef87ca1bba49dc3e520f124be1f2952892330f94aca424387ca090a486c3e52c010b761f282dc92170f94a88485b87ca546a42ac3e526c91cee1f2951c806b0f9401a46f387ca4a42347c3e5289518e61f28c368c430f949e3406787ca019a107c3e5041d00661f280188c3b0f7cb26461b83f64c5a30cd24b0bbe110a2fcc759033117b60a293688b03130c1fbc58f13d90c3e18783f7181619c460843f78cf219cc66e430f99be304c33a8cf4801f1cdc704800f06f60e04b3143098c061a22007c309001e37fa184c309001e37cc1fb9669070e0e04131830f003e37c40ff8e030d6a39ba239c46b2571) (ReplayFast.packedGroup 6 0x259a482c905182e259a482c05b01a644b43ed88c51206200c4a74903891a25123edc3dd07be1f6a46dc6870b52055421883dd07c60f7c1f0895d129624c48f68c17118a163489680d309b6207440b883709e21f6e73181670086384a343c5a902aa10c41ee83e307c21cd448291cb113e53742c2805b106e1f6c94f880711161bf407680f90d0e236c0c088e5123e24c246dc3dd07c2237448f890e8d0f1a1c481946711b5241639e87350b5205541f183e10ada2bac4848837253e207407c88df0bb624122b6c431129615b447c48f1914610c42cd88f128e201dc8e591ed1a5657d406e88c912d623344ae894d129623e40aa856c92d7034c4b58e8f12d123260b083751d5605b45e581051192090a755c093011e0062747c3e311960fdc461496b8b4224244b3c181122924260aa818112cd23c64518909086a16844b58eab11e222ac3e888f592c62272478c953086a16844b58eab0b1616842cd83dd07c60f7c1f087d12bea06244b188f111864d2c90f80d300da3a3c47a4eab91a2253c4588eab23cb062448a4eababea161c2cd83dd07c60f7c1f0934b243e034c03689451d1f136c121849b103a4cdc9168083090525ae21a896b02fe22c24b5c1550b421f440bf88ab0ada22724b3c9110ada23c24b2c3c510b605b24b1c58f26a9253621885a7127d15b639a83dd07c60f842c786eb0ad925061ee83e307c2161c9834909982e034c21a85a107ba0f8c4a9858709b6207c4229479121222d2451c8a3117d24f604991cc9147228c4a949339182232a490c9210b6d24961df909a92433a3c229491f8cf2116248ec48d1279246e04980be921312c424d894091cf1d7c0cc48c98af244da462c3ab0b3a258c0b1802f29c60ffc3068ea691830efc84d934a917b207ca2a48bba67216da457c48d1191228e218896107ba0f8c1ef81850b42061c2c388b5122e51c449c8947091a16dc4218845102e207c278812d09b51e3621891e9122510d64b084318862255c4578435114623144a983df07c22494945859727be4d2c1ce805b01a6200c49c94d1128e22d4043878d105e242407893d7117d200e1ee83e307c2200a457d35312a510d646289530b2e4d2c06988af086a4a2c0aa85a9246d22be462875712d1228e4928947092a259a3edc3e307be1f6a21ac43112ad10ce25992a288632314219843128e224e2219c433116910c62188433086a4c7c45744358862122446288c10a3a16b42cb93df269634142e5805b01a61d5c21a891f0942253221ac3dd07c60f842c684db10462084406889108b210d43389316886b2594a3388e6886310c421988c5118214741ee83e307c2165c9ef934b00b6034c21a88ab10071634286c45312d6136a21ac8c527be016c222839d11824dac60983dd1a0a14342e287570d1a44d44b384350cea23aa286cd05118a4f7c02d8c130b2e230428e85ad0b9613bc286880b1006049c1ee83df265514361ee83e108a611542c6867511c510c6460851d07ba0f7c2868823100a228c48d84310c9224ca451c8c50866230428e83dd07be51c445184310c9222ba286c433118a143449694711155143646285972696034c21988c10a3a0f741f184db09be163c36d83f5126e51c44584433918a230428e83dd1176143445e891d125a10cc400881f11be24dc2cb83f526961b6c06984de923b22f428688c5118214741ee83e1123a10cc400880927be016c22984550b2219a4a49894e923b2314460851d07ba0f8c2c6891d1046136c0699408923b22f428688c10a3a201421948bd8a1a22ec46288c10a3a0f741f0891b123e163445e892111be208c8f993de917b163446288c10a3a0f741f183e129260fd433486db2659143645d88bd0a1a246a45ec8bb0946125c49448bb918222f42a488bb118a304c0bb88ca91bf0f741f191e4917b164c46285ad11be22f424485cb0eae24842578964917b237c46285932696034c60988c10a9214741ee891d09be1b6c1fa88d102ee22f248ec0a9118a230428e881d104648b4402891d0eae10cc490491d918a304c2c985ad0b9628444a288d10b56480246fc8c50b264d2c06991b31826230428e83dd07c6163c26d88231042201444888df0866049a46fd58111ce12bc46f450d89222472176c2ed0a1923062d688c10b2e171c46288ff12724f7c02d8c13091225a44b3843587c20f742c88453101a224c75581270ce21cfc21a86e311c6341445a51f3901a016c22944358c92128c1ee83df07c211444058803086923fe2ca87570b9123062d6896723e62304462c8ff122d23062c985c70b92304c12091b311fe0f7446288c10eae4f7c468846b08da4c2c3399138a3e716b42c985c911fe47cc48b81550b261d5c9a580d324da25a294fc3e307be4a7a47fd2a71272259c4928953270e25a46118c1701a623fc3e8933f117d23fe29c83dd11fe251c3749383266a137a9c3c53923d109062c982410b8d4e0e1ee83df0c92125421852eb80564baa9b9c00f0b054dae93093b32c7d4da6b2f8512a6cb0e9c91d806b02be01ec6c4535587ba0f8ca0192878dd64a1a9a9c53912494a9e9538966a67f060c45a47db8fb64ed2219c3dd07be10ca99ac81f10014c1e9c884daa54f249499a9307254e253c32483dd07be163429c93170862200c4055335a60e24941ee83e307be0f844a986490b1a)) (q (ReplayFast.packedGroup 6 0x168c6dc48e5850e3682471c8e317fe0a0c5cd48e384e209dc5c548dd960a09c458b48db8dca3ffa0ebccd303ae011499b48d98c962f1c1988bc491a70cb472648d18b2e4f6c0af8027119b0f0c88e804f2595232e60b819323d923261dd83432785231e06b8c34917b033445e48bf982e03748f6946512ca01b412148bd808a049245ac20d1bed22c63ab9430915f1d5cad9422d80b608b2456c649092a46b2308c61107f522ae109891891530cf4ad244318d320ee4a4442c388620b0c4b043df877e16c41ef8e3882eb16c431c8174914f477474448238c5e0f8644d86548587208c16143dd87560f848e483dd02c5228e08691ed113b01b403e8018913718143018ea6880700ac20148238a6a254a403cd2b00ee166cafa80dd1191200e07289f5113e217c086814c8f171e2c8eb80e301ba3aaa3c6c3a728551e2e08491d323ae429c1be83750126057c9e0885e87c716c4755816f0f1a2f2a1f0c02f274a0a7c75343dd91123a9a161c43112c20b0c2c3895285870b0c1f189690f160f741f047db8b6238e41df91ed182e0f7e0c9817087bb0f7445f817b030a234c1ef88b487bb305c06991ed07ba5384469895302aa16940bf8941116a51c43ed912c87c31e2c48b81890302061c45a8c231006231c46588af07c1200e8f6806528ca305c2d88639117e05bc049912c8fb7231408687db1c451e3603286388f170b0c4ab43e387c6255a21ac5a31c890f8e21a83e311a6162c3c588b50312245ca708185117d1e2e1ef891723d2254a1efd47107be24e21f1c1550b4a47844a943df886225841ee83e30b620efc71c81712ab6251c04189530226217c24683df2ca622f440a4777a8ce09bc3bb46878992044c070932687c316241ee83e10d0e57f4229468787ba0f8c405882114910f7e1ef83e10adb168c24144f1893216da161c435114623c416184f10f16305c34385a107ba0f8c069856d125a136c40f884511a216da3c5c8a311e20b0c34385a109e20f741f084a70b1247b402d89208d0f13c445388a9182e034c45595fd100513c6411878b113a13c434385a1100e229c45483dd07c216dc22d88450f1a226a403c5a10f160f741f08189121e129c2db845b108a23743c6c809074e503c229468789e2208c218878d129513c644e88230f1610c41ee83e12ca6016c27888ad12621a1c46684528d0f10c4343894a89e32274b2988230f161cd42788807114e55d4454c48d1151201e3c588071162234624d8928916322c40bf88c691634d2c2b783df07c223041df817301da020c4178928900f1684b29805b07ba0f8447144f18b42016c1ee83e307be0f84455892d094e114c4038817106e13c40aa80ed12652276411878b07ba0f8406980e5113a2344458805b11b2168446d892d11c7129c49048df9012382a46dc8d90b421e2c1ee83e309b6207c42293550b6e129c47948d98862252c4988803119b124449f489d81ca10c446680e511b2034c3c5889d11560624488489d8b420f741f184db103e21149aa85b7094e2272458c0e51046234445888d9925a258c47948d181ca23d445548b181ca10c445888cd91b2252a458d21f0ade129c458817f2aea232a458c3bf02e2050c9e1482388620f741f183df116224dc4ae84a70b42162441180d3129e136c401881d00b6017c40b88eb09e20e9c076818902fe058448a892511a1208e218895d1046594c8f24823886225742c485a1094e0f741f183df07c2016c2298807102e13c4076818902fe245446088d08f1710c42c5859112611166080810b10bd0b0e45188f1058611642b6843512a6305c06983dd07c6136c411880d23da016c1ee8947109a24e22b6c4311212252c2c6893088b310c422c85850aaa156c57591cb0ada257222cc96908b2034c1ee83e312a6136c40e88170f16039421888cd11b3258c47c48cd81ca037407180d307be296c0768e8f11873aac5e4445988620f8c1ef84591296253c465892d0b421e2c0ad90a7074e03b447184f1244a519a22cc4311186257449888cd11b201bc032845906ca244a46cc43107ba0f8c44f815b11f20e9c37588e509b24a14a35445988620f741f0805b00de019403a824311ca37a433c88ef08b253b432248c392d216841f183df0f16227c0ad83a711b220ac27880ed214e258c46148d987ba0f8c40f91bb09b21bac479946711b11e2e02d8075127223b41ee83e125211a1e405882111bd0d9612188c08587228c47883dd07c60f7c0aa85a90d0e236c48489050f16247448f89370586594c02d836509e220ac404884d12890d9607c85db120d0b0e1ee83e307c2034c07284db128223ec411882706ca0db4406877512061ba44018451044e0b0a48fc8db12120f741f191ed182e2314069912d09b6247c40e491d91e2228c46d89090d0e0f741f0894f125a47b460b88c500b644b448f8807123a114a48fc5a902aa0f8c1ef83e1102e20dc3ed84f08f171a1c3c5894f285e238a3c5c8db12121a1c2d4815507ba0f8c1ef878b23da305c46280d3225a136c4a087db2bd620723c5c3dd07c623ac03a85db0172594c483808301a642543c584da920b23c445188db120a24262c385891259241645188f111b61a1c482881d12ce0f741f18c1701a6136c0c08910920b236c34385a902aa0f8c1ef83e1102e20dc2788909120a06044874909a3da) (q (ReplayFast.packedGroup 6 0x1a6c4d285a52366585451e8c3713d521360c287fd82fe296234ec0e5069627d444f806b003204340a5469b82fe46cc0ec8b5902fe2dbc0bf8b7f02fe2c7c0bf89ad16c91216198864b27e5120e2d1848d28f110362d281550116123421c94791086211491688371012121424184c5109a1a7434d83f107de214c3fe840c9bef168c24690789baf076452d8dd71bdb06044d24dd794b6280a5b8c48d13f1296e0ec817f03122d1a4d6c4a70b46252c482c81328f107662d883a703b20f14106817302e2026431c807b2bee056a472c23b047e180c9fc41e98aba0fda0ecc1d90b620efc0b881131c72538447281e9124923961df955b014254ac00580eb2ca50b2634c8acc83d316c41df81710226556caac820f2a56487cb298575059107660f481d914061cee0c389888c370a6c18a943c85c30c6473741e983124abc0ecd1d306fa04249fe85b103d2062439d82e1120a0b849fe85b103b10b868e9837d0ac2475c08491b3074e4ff42d885b306a61a1c5c391cb01ca227c3ae857100d600641b984b70086146cac582e1011a186c6bd926f140a34bc4d690d48e7706242d9873b0ec20d3447286f70312359c66786e51f8d253629a8d528e770fa40ecc5b30ec2239437b8ccf1a064b5c0ec41e9a3ae4ff439d8cd30b6646cc3b081e906a612ec50283730cb243746bd89ac83d3474c1bf810927fa16c40f4890581ca052a0f4d1b3074e23944b088792252418485590fd03d24dda39dc5b32366584c8e983ad06fa4ff42d889d913e6280c3b08a3b04fa1cec1a689eb11ca236c51e48e58b3a47b46838d3112b21a0c880473b8e760fa61d383e88e771cec37b887921fa44a41e4831b13b51cee2ce91ed1a0e34c44ac873b2201237e46f86f08dc323744a68d31111e1674a4e86e12396305c4728a3114b624149e290691a3124164478a3111ca1b844a693e328622dc44824a5b94b6066247bc2ab11ed36d6a8280511b430e24165c2cb27963a9c5e4c5d91fb9253646e888f0eae23944a68a30973700d44b3d20b2795253652d8dd69263004c00480ea91db005c06493ae91cb23742ce888f073e28c460983bf2696487ca3288e511da25ac49888bf14922434645896515a212ec386966f028619648854931926228c45cd89669263223c052840b11da28c460988e5236635b425d8b7121b123b64478c1311dd23964768bc91ba9223e44789311461223e46e894d111e28c463e88e512cf102c4a2c0a51ea9223e46e894d075228c48d991ed18fa234403589671ab6060c20580a5128a43ec60b85af0b2a1cdc3a48add111e03742219271099a160a4a2c70d1a6243dc87c89450b8a1c5c8714945a1b225146ed4d1994221732653c5390dd21cca63ec3c51729191633a8644917b22f41304c4f8a6a313a62cc2a906212ffe03d8018979312746da48c78a7a231a5c5c6e901ae51ba5aec05f0cea08ba4b4c69925a51b5636a80cf0999257637480d72bf5252e2d18089123f1a6470348dd9bba28c448f88dd18ba0a2c6ed48e591ca2d7246ec91f0dc228c446e839b1296322c6ed829117d5252e48f8a31195a09fc6ed48dd92d2237451888f9126325746ad48dd94621b8448f894b126223741ce8c8b17922e2c1458be897930a441418c5a978b0ef4471c759245d237646e8c5904e2329a46ec8e3073a47f40bf88dc97372e6c654828b17fd2e6e13f827118b52dc65b88b9b052232a25b8c27f04ee2fa2498cdd7146224c452dc17f16e924c651886e11262252e52d8a311ab6252c0be8b7096cf56bc68c4b5d97fe09ec6154a5b923e28c452d82871ab5296e370896918ba29261e2820d074e15844b5896510b6090cab2817292d703fc06e8dec92d3247c518896792ce31f41498ca892cf09ec13f8d56923f247c6ee49638bb24d224b0d3f52aa5241651880a3014a24142058ffa928b12a46d2491f923e1b8461c8945127d25760be8b7492af0dd4a95495387de114a4a7c32129b5250625c9288923f375c518817f16ea1b844a683c7123e24a451895c9128125366eb894b9ab60624518494792ca15dc06e9322928b33b43758dc68ac30e9c2b049419b723174a7b8da4923f356c48f8dd6926f4b6444349338c9650da48fca3102fe1b8449b893316ce1b8c48f87d1127f1bdc7ab4933946205fc49b86e1077e24fc91087d12a56167c4768932927f28c462e8da5113232b249cc89d244124de5ba86e1146224c64988db90936168c499cced271241e46e34931923a227c072836580d60d92496c769107524a62cd92212bea4d2c03680dd04862592492c3bf2785248632583310e6524164828b1701122d7248fcb1716a22264582414f81ca053a48ec0e300f6594a370c6e115b91ce639c9170922f0ecc5ba48f98b2e4d92370c8f9030628c2161c2c30dc120ee161883a90a70b0c42945d38586174a3b3c2c30ecd1da61618768922b0e9c468435d81121a641ae48f991f22b72489c3bd0736083498991fe92230e64a05490f8ce25572484c20904e208ba1aec671095209fc8e886c506c20d748e248f991f2241e518817716e9241604280871931240e9d9926120d923e647c88ee91f70e8c46848f99826356a3b7c69901121dba115d1bb0e6a57c493d855b045523d642d959e91df23bc6eb48f38b462b22478c39720f523be518818515b923b624d8db891d7) (ReplayFast.packedGroup 6 0x214c5b751df982e1cdc1ce83bb23be1e6c95453b7830a27629dac53320f11ff63fe956e92f725ec51e89cd086a289a9d7c43516c94eae53f889913114e8e29f85b6a737067453653958cf237929c8c7db16fd39461ce8075032a3944b29538f947a519c4e6538d9702519c586538b9972519c60253878ce219d453e53838ce219d45854c1f8ce219d460f5377957a0fbc56b536b95ca14dc6e853279c0e1a64543530b82f62c7a66ec4a5094e26125b8c48f19b921364268b708a2b1454993420f805e4c2a02cc20f00b1257619c895c96bb0a2c5ae490f8b22243a15cc02305710bfe17f9434a63f123498f516f8d7a45ba503ca39140d053e1a5814e87d30d341f448a38206228a8efc3bb23bd44761e1911c9fc714947f15369815207623fdc20d27d117f62fe87faa6cb0d2437b423ba3fe08341de839b0475087639a821c832f0cb40cb4369871e0da2733c3271ccd0f6e1d583daa6c70ec41d98b10a6ab0ec41d98b1ea6a70ec41d98b1aa6930ebc6914543a692366c9a48543092635c29a4c3eb0a85270e0ec89c2925b24b469e848d1a8d24b624c84a51a690fce33895f087e30fcc1f8892ca67f168c589524584de29ea66ec699152f19d499f46398c7205c2548d24528051c461c78cdc8a87150c0c0818714b2150c0c481870b664ff438893491cc646bc1aa875d152e1bdc89486e50dc62a429a4c1d912e625dc4b8897d130e445e1908776952f1bdc2d98a9715aa1ba429a8553222d1c462d989890e220f8a3bbc3910eed489ea6992270905398e2d886871cc601bc0328eab0c7205ba945c7350dd60c6414d80d70acd398e2d8868726a6230c31c8eab1cc5150e2a193fd23a32ad47eec17b168d2ec64298b3e8a87150c55a817b255e2d1c2d987108a872ad495793491a8252340bd8bb116622d1459e83270a86168c2db845b108a2bf440f91bb074e01d48e8815b167e034c37184df24f2113c334953b06b23f7a5d8d48d1a964a2c6b385a30b6e116c4228c3323764fec03a8bb10ae61a1caac88c31d563f729a9c3a301d2056a9a4cab5255e05ec1f18b46a67f09cc36243e38b621cdc683859d23da51944ac88b707c51c462d8875d0e2216748f68c1728ca0f8c07088b7267730244ac91e0a55f4abc501533598ce19c4634532dac5258ac6424b7196e227da731c17306fe398c5e5532b837600b40148162a64f27644d2808b144d4c8e3188510a3071b4c8c152318dc628ba17fd39526760bfc28b4b99a4622e62684c89b0ca50bae1758d08a6274c4c28b531f8b46507a354c6a91c21382670d81d31c110b1e3748b6c84770b1c11d53178c0656d2906c5d924194c4e263870aa6174a349d28754a5cb48c49725307a4864b96b36929f840653140fe45158a2a021494f451596ca022458f424f87121b641278514a5b3010410151f9841a0e6ca1f91f8a2eb17549b150d5a1aa45bc8b686b522e945be35886bb22dd4ade91892b70a2d4b5e2c5858915893afe54380850112293271ed5271faa38f478c4eb19d7e07ac75842b19e9a3ce40f58f94813b0ac404e80eaa54f003c1c446d98afe1b641c4405980322ffc02c529f810e327a948c42d1ee54a2e2a18ab4a4f709d44ec526d852609ec1468b9e8ddf18c428b45998b321bba91bc4931425489613d8b1ea4034ea411f4d73821216c49b492e49473126c51c84b11ae547ce8b986ad22ed47a637c86d10a2147961d3815e943f04340818a1ea3c719fc8f0d3ad1d4d471613d8293150946c63328057088546be8e291af2361477629a8c7aa3a32c8441e8b44a38b46bc8e251c9823a045400c51c586720cb454451b195360ccc65d51ada5ae33343718cc6a2e30c9c5d7510b8a8625b250fcbff23d9285650a848d143d44064fd8a012806276a87ec5a3144d43de5ff91b0a1bb15c49c650d9940628f4a698a2ea1570a8c18850a78b16161c516507b9a960224642436386c637ca834c6e309b93ffe7ca8e291ee53f7608c8639041e0162737c06b1cdd3a3e7478aa5062a2a625d8cccf1762359a747c31f065632fa57acaf519c93a2e30c85829cdf01ec31c4e638ae6016232fc20d0cbd37f692193c92421302600b84c927fd197e1d3865e836308348f18c09036237f2604c34d03563022459c10d11652ffe0358bfe9c8b14d46a14e238a6a150c56b440d8b0e1032709c2a903c537f603580189baf0e9c2b884c92362057c03d80ea95eb344c6d982e11b89296e2d883c502e605c4089885a909b126c2538d34881b16246d141d983b22134206956e909b0764426840d881a16cc52d94311c261d62429c53510a5296e52d8dd714b607644d244cf8872133c2284a5b874e10348d981d902fe296ca4a8c8b1bfa384c57a8b6c9c273abca4a83bd0ac2083460b91ed03c62e6e06e8b9a95eb16cc5be86f715ea2cb425882910dd212ec86d4dfd82fe16cc39e86f71bfa12ec7cd86e30dca2c9a6ebc181140530de24f926a9167040c00c4853894a1624371867124f2224444988951042203441285b70abe157422b947d28dd1a764d0817b13091a6e4c7817b12e510360ec869b2ade375c48e869d0d36276434d8a2f1bae24744298c1701ba47b403580190066016c06981d90d3626942d291b32c2613944598a1d13d630dc3748845103e51bc2b2840d144d30de50e8e8b1475214e34d8a2f03b2)))) (q (q (ReplayFast.packedGroup 6 0x18143aa530b85c602fa97dca670e5d4ba61498a5e9c2708341e08e12a4f30b245434dfb891e12a44bf4aab9bf6586a397c6372486099237dc72f06621bea54fca9f06422aaa4b9d279150247144b9527984fa09fc4bc4d959826296249ec649157921fe5ff923a90832dc455547d38fa62102414c70510fd018e10b8063030e3502031c21704a236942d0852b1b5a05ec5ac8185143a366c24c80631a2203cc2068da30e0a16dc414944680c7366c6d685b3127a3d04464940f1b5e31245eb8c97072e19cc142869900c524f62ce91ed285e24f4a07806523be4dbc9b0892723c133fe24d8d9487ab0e641ea4cfb99fe101c67d4b3181e603c45984e79863e0bc273bd32d13ad394619f955e96372c6c1448af89c732c244298b02932703cc0788992976b591c6e74b93891a55d25c5c21325252a5e1c7838d182922ae04b88fd127a37a42b78579022244dc4934217830e085a3d7c8ab29e514de0c28a02842f085c0c282510dc214ac2d085890b6658542db8843145e15342618a27097610e473c8e77106d0d8e639894b1a2508be3828bb4842f094410b92e91ab635942958d4b0b1212942db8845101210e41178c330cea116c37895fd1acd08be8dd942f1ace3554a4884c306c5085e128822f042e509429b85a10a5616243d784a50b6e211c3b888451012210c40b85e923da016c54b86750de2115c689856309e703cc38284f2952f3134a0b8c208bd316cc2f447af8a5616842c48d231b86319c24684350b6e3794422884723da20243b8941e8a6f50942d986f30a6d085e2d98f41119224f4a0785370b4214ac3d782170b1212942db884910de21148dd938b152e2dc422d8dc4952f31345c993350d3209e436247af8a5616842d98f410b12370c6338dd1091a10d426185b71bca21148f68c17103e01944978b8b19ed14de2c48ddb1b72102c62e8cad1b8e12942d18a970a6e1eba117c58904a216ccb1d8e391ca21294a14852b0b6e210c4228817101246ec117927902f62cdc586938d01e619d48f6805b08ae1c14abc422fac76162471c8e51094a50a429585b7108a46ec3d488430f9e4c2c0bd8b37076a4eeca158b0d23da19d4104827300b64bec11753bba85e4eea71cc5b31e822324728963b094a1624a14852b0b6e2124437817b161a38e457b542b82f64e32a14c17b16e94dae9b58848a84b0efc03a93fb2ca615bc9e1955b24b205c210bd1ed182e477c032821726de24bc8f0540f812e50327a0c3bb1e8139460bd8b7e8de7025c72841f7812e0efc1cd820d23fe4acc70d940f2416482437981f729d1507e02d94178de219a475386db1ccd50361e1940d02d9503e04b95931bd1503649e811110be02e2993d465264d501e6a49467184d4c9e95e8c1694b71c1459b497b81e603c459b48eb8b4223aa128c0c9158e0944064818512f622e450e497b819205ec5ac40c9819225ec9938251280e296ca06898929ee5194573540d92f62b32a03c1d914fd2ace5598aaaa7f306244c44ab392f253dc55953f58cea358a4bdc0c904a2296c0c2932703b251944bd40d7864e0e4c14d80d72b814f362d18d4aa64f03242d888fd04a1032699380c914b14f062d995c8a64f03243fe93270b4a03242c4942f23da016c53f8ae5094a19d49e6880927814f364228e230b6d4f2e3a29358a64f060406493271569238e1de85b311c54f1e142819d20dd4f063788acca217543c954469d961219e45be40c981921a740bd81d9030a263433a84a52c6e1624885845b0b6e268c42291ed1012016c378899aa75707241005391ac6a2802949c3c125254dfe10681949fbb1e6c07540c9830e03247ee531da63a1a2c10a8262a607024404a801891bf02540e582648b3f1cbc19786fa819309441de93c302f64c9c8f6805b2a820324ab486690b124e442528b650b46237a064c17b04a216cc93c93272a8247b402d8c1728ca0ef41ce80eb01924c0c2ce87370b1230242cf9391094a16dc422880916ca1bc433a8b0ca6d721bc22353278b662f141285279877a3d06917942f0eb1394625a80be9c7319d42234e07841a394211dc07504752e66252845a8fbb1b943ee4b77904a1ee2478c69904e623c2548d3f31079290e42989c48f5f530c2db4773abc621122a1c6750a8312943f087af28d906fe1da81be84a315042a18ac702f606145ac8a1d0fb6398c9fe8daf19c234441708da2837f06fc12845418a861504543817b030a2c7c4ec87db1cc64ff465c8c6d18e60b84652469b8d3605fc0c28a4289a3513c26892788a83150c2a087730fb638e40418ae515ce2a440ec93aa95232b5c3ed8ae71cc62b3454c869915224c7a3b9c54115ca129452c85a50ffa1dcca178a7f159a2bd61398209077210e434c94968ee715045738ae514b22b5c5668671094a16942c4808b264e20543b9880923762124a27927909a616da34ec5b316ee1a722a0c54327821f6c0c2854103b225ea2a0ce3901060efc2d8817102264ff4aad87db0b12398c42f8eab014a2bd4b29921f0b461234886802d0ae24dac34c8e070ee648b442488690b6e2a5c28e85410a6e2e647bd8f411e564dfc68b536b9bca4dac6e88df719ed4dfe0df937ea78305ec0c2956f0a864f045bf942f161a19d48f6805b094a55043f0887316e22d923f0c589104a1f84a3f53c182f64eee5c08b7f073a) (ReplayFast.packedGroup 6 0x51c42b246559ed204cc7884567867639a22b2ca8f16f50b2e19e82a32c221954988862f1d21035e048947118c62a543798cf30e6e02441cf8a95077a305c54f82cb0712081c069929d06262b846d5839316f6347caf4829b1b9a163406b853d0dd21f2c2b388190aca231a54fc091073e228454a83bd150233cc5f88dab153a0a140ce867511364c4498e906e953b33cc90c8bf0952b318c54280a5196609cc7aa4a8f996636fc52e8daa951b09cca4747bf850a1efa542d54b196502460488d60950708549094681a51e520c23d459981161a6484a878f25a502461d594d1012236aa1f1c6810b3102461e38761088a02445428a831a0e34c43a2931b1a620f1c0958aa116f60f8c60b854d1d0244ac88d853116cd2a166318de10cea0f1c3b08a83088a024419c82890e6e0eac6838d31182e47b436d860b01a6016c345816928c6179c3318a8516324a4c5944a8587864cc20b4c38f02d12a0e1e3844502f202423dec7bd06212a061d5859d28e64caa53ad2c724464252539cd7323ad29863e287e50e2124f61a0893c949b0e4418a822b19a902460488daa918701d475588c3020a01624e0c3a70ac201d40ad80b901ba4c0a4b8c0e302b925b622c814a8f7f067483842378ec208da048cd61017a1efc4b68de31bc225c41068391292222443e38e950122347c1c894dd26fe3734679819b0dd60c5415f40918392428c3fd8347012125c66f18de1196620c46df496d8f7e1a346d48de10ebe318c14490f4927b0a8c16c490f80b6227a3dfd42f0f7d024604a80911c060062420c08b123d1efe6f080bd18c619d42ce91ed182e472c02d80d319e637343ddc28919811e2619694da81bf037c07380188d470a2433a8cc08b5716748e582379a0e4f1469840bd95c202f42d58237158d1776145839723a908de2cb82370b5a2b9456b8989159a10e42ee84b90b9517762c693df00b61d5c57386710dc60874487424d9d9e02ac7a44237958e5024069823711ba2b945738ad70b2219c4371955523b108de56386e128124f7c6fc875707ea524c2ee94310cfe08dc1ec91df2ada1c3404e91f712621a8c91f898915ca2a94543870504fe09322eec757073e502c2ee8ae48e4f16543ab85ca8e4714e489c45ab817a2b846098d0515ca2b1c3918ae714fe2b342c883972922224c40694150b5517762ee8d948e4725c452c85dd94fe2bd454345aba70e39b21f9c4c320d10d86261922884ab19e4a3394f11125065e1d888da817b2b1c55a8ae1017a0fcc572819704aa23e45434255832e37ec16483b104fa26245668439011248ec1d3805b11a22a9419085ab29b60d8412a87bb0f6a1554404937708a50fce57280bd15c20fcc0cb45ab8fd221bc49e8fd889531c1487c43f3a42e2a1c90b80a504fa0b247aa419f8b4e067a0cbc197156908768cb873e832f29640be8d05131102f657080bd07e608740cb8ac3130a29eca7b8aca832f0fcc2548a6f032e2aa2254cac707e629fc1c89491112621bc3d686710eaa37ec36486411312017cabe8369033607cc189820514d9087657080bd07e6485c10e8ab1150a491490b8a8507622b0c53d86790b22293210ecae1017a485c1f9821d155229bc4208a80843b2b1c57080bd07e61cf43468a7f07225244449886f0f5a19c490b8597014a2a1c1d8877705923a7c10e43f395ca2b1c5738ab518fa29fc33a8a8707622e548f683c300b60e3c543946d0f521f94435911316e22a7a0b4c7bf28d902f6570938d017a4b240b48aa9149605f44be416982d229bc0cbc73d156505a62c883f3112621bc40687ad112220843aa83910e7a4e1c2cb8169148225b4abe84a900be4754a1d907508ae1154a2f83690e4e1c8c2b18a45215e335c26e41698b220fcc449880d0eaa1cf49c3817d076622344ba83a327b6016c736897e817b4e3457080bd15862aa45398a4b0ce60a241d98597111a2a341d192ad27b62afc02d858f29a61b8cac18369040e082419b83211506298454e809527d102f69c68ae10bba29d453d8a55150a165c55883b30cf20e442c894671122224c3e3880d159610e405e848908ae016c0b0906d0746034c54a86e5065a270205ec73d15620e441d99467112e1fb456585ab11161e242cb81550b224acc96a83cb0a3a0a0453494e7255a2a545448be7032e2a8c37e82990782072418880ed02d2020c05e826110be0de46f34a75956a4e3439e938714fe0a242c883f32776224a2eed245048a16442ee8ab114f64d4c33c8a4d91b657c454a889307461eb4a9093da8bbb17745378841a8ce224c43788408bbb16441d8839107e6224c44b87ad10de1fb493f88310e7a4e1c2cb8a4d02aa29d410ed46d0bba2dc402d821d02c20e8c547538da71a2b1a964d2c91309505e1f78539218e171485e49538b1a10e42458952a5670cb49598a94a71b2b9c5728ab514fe47b402d867505122b3456b858d1cda2024435938ca77721bc9c6d075024d49169c6924515614e3613e827314dd494e19687108f7f1efc3884af594ba2b32544c3b302aa0a6c0cb46398b6218e252ec48f0b562bd2194c59111490c76194831d24a50ca652e832915114e2e11c81fea6df0de41099504a5f74bec20952b3a9ce4ab61d194eb01c2217c0b04d79a56635e404f91f892e31d5c956475585120a4c4b84683847245221d4c3a90d06)) (q (ReplayFast.packedGroup 6 0x27d44cc885f021a052c189834d0eee26e472d8b02933341ac4ce94ff1319225e1d180e502b627d45a7899929a6537442f889715fe04343f6814b06261c42729cb810f1f2e1c12841bf8f1e06fa727c04f0031380e26e8c769bff14d45814dfb80c6294263bd08b18ed35fe2c5858716d9335e935812698ef1f445744c1189ba2d1a4c7cb87211609424b6c96d04fa09bc584496d968609cc57e48738a8231b234dc0e512da227a2a0c54109ba1a6c4c78872962f162c32884ab2821263e4c78af9869616cc589854b2c4d263e3e8898f02fe27624c7c98f16222c5425385352aea2c5c99f936908b62be2589c34b01ca594c57ac14b00ca01bc45949698b665642461c52911b921ce34d854109ba21cc0c087d1162a2c449138b1290e72c3c0bf89cf07465344a6e91dd18ee2fe421a8c788d3715045c38cb881bf037c0a9454198da13742a08a870d3651c4031454195ea2ba426ec54109ba21cc6369571190921c63ac887090e713744398af518d921ce26e93b7150d21a6139896889bb13746bf80a5118653846728cf719da1a644348c15073635b44918bad197e1c3413c84a890d3339467b86990932168ca708ced11e233e41cf852923fa2eb4668886910e6470c40781bf010647bc65f48c3982235fc26e94711185304626e89eb182213748d98ce519ee33844d68cea9823304426e89ea982335fc26e8c1119ae53842d986e126be1d6460b91ed0a52379ea7083bf0c263a840a181492aae4cdc02187b29b2b175491f4d7f89ba150466745d38f4a174a66bc4dd13d6061454c4c1184fe09c46084c219e2e3dbc0978efa8a6f0c94a2644dd89ba1bb426e85410a6d25be38289f28a6f55c429b480f904a203c8dc85b68a6f2e1c3e88a031ace35046aa84a7113255d461981d911b913762a084dd0a6e51c40318acd081a308229bcab52116018a26ec5410b6614dc9578cd713121f6c2ce934b1c462b5c2a68add01a623cc5668dff014a161c261947915ca1a644b78845109209fc1a4881f10de4454aa484dc99af4abc29b80630b661f6c711854d05ba1b840528d730e1a061451389f314761a64382918c91df1a646a5453791de2ad429b88ef99ae0e642d9898915ce388c6bf88ef07bf0f7c1284d7f95ae162c6bf8ac7094e55d26bfcad70dc646cc2cd8a7f29d607d406994769ae70efc19e95c32399335e0318cd72366018c1cc83df0b46018c46e852b0b364d2c0698d731afe126c51e90a7145e0e5c1f99285183935fe2958185147a429c51785b726720fca6b9c18513990f7e2cd934b07be058266bc185144d30861df91b712df29b457282790c960b2424c86c710e6209455e878d8b46124c9d145418a8225bc1e385b30ec2308466b8ce50f1a15cc2d54cd792de201c6104cd586422b0a610c541030e2a62461c06315311e363c585a319c233b467c8573091a305422d852719b115ce3c693fb0ac203742b988c28a8325bc2a086ed15eb422c57a454192de1bb42a04be798ba1c14610454197ce50bc2a08be6998312342db4be7a116018c5638acd15ce489c56b48f38b4223ca2a0cc2300c609445638a7f15ca2b741c7867523da2b5c02d851f0a811cbe6e286991bc91bb68e5889f00de019437640e78e5e039c5b8c109029925be4b78b678312276257ac063150d2b0e3828e7292df25bc4e8c18913d525be0c4896f170e1cea4c3c4b1094e2b0a29fc53f0a6a35fa4b7c3b1031225bc4c387d115ea2744189834d147a2d9c13a89b696cf48c47294987930e061c8d9897f1302489c4be496f92de1f448e5856f15762d9c51e4acb84de27124bbc2b3257125be1e383b1130e162c0c3897f1596260437192271ca625f419b896f06420b7434889770026476a4c3c187130d2d9e4e689f3222e287257ac0e5113e01ec035824302952b2e13d937a88fb0a6c1da95e708f90afe1dc9442843f0a6c1c987e5043e1f1415f4885876e2214aeb4ab380ee0302554c39d0f55087e39a87e30fca1f648dd821e8d034b7c3404aa38202571254fc08b12d12a562c78360951f2a54796422b84561f9249dca8f12752a761bb934e81a30ddc0684a959f62079c7a14a8f951e4a447ca4a8f885210bc7bb4a0b9f2a3e4c2138f82927740547c948c7801652d243ac695225120b6261882d258d0b560a882d50299206e085810100cd1d9e5058ca68e5f475c4fa8eaa8ddb090c2b8856f02e205bc1be80931d5624ec0684091a85e02422b3c76710ea1bb22b2c3a52161035e397924a812337846318567050a02442b2839f01ae322ca4a8cf30c96206c32c8a9d21ce5004abd481ba906196490c4567812215941cf80d719162fc22b2cc631966159404880d70ace0d2c9d8827317e2347c3259551064a206a2b3cc6319e615945f880a5150a2a043df456581ae2e1c048839f01ae0d3c45080a5150a318c6798cb31a3e09cc18d90b481af02441cf80d70aca0efc8db8567253a22e46f491b50de62fc43868c631a3e0a143258e4e90ef21dc37646f3a406495482145678122035c2b283bf236e0e7c0528a850ace0f446318bf12b1e0a14325909721d218cca8345678122159406b83bf236e0e7c19e82cb150a0294570856717e11596048856501ae46d4aa2839f253a51c460b956915c20b443a283e118c62dec5f88d1f01de0a143259039290e549a2b2cc630122) (q (ReplayFast.packedGroup 6 0x1c4474487e50db61ea4a7c8ea68f5f23f46f480970ade15e408280ff10be44dc4b880188a971ba42a546ed999e538467645b58b6a371a349cd5529c2371a2dac5a109ca368c6aa8c57271236cc21a8dd3073e47f46e88af517c9123624685b7109e1fb49294581893641e22a5c31b2bad0f8e18d88288463147c2c041b79ace352c6b288f1186505d628f907881bf08c42c3858901be06dc0ba908b07c606140bd899c87c7293c0bf8980836f018c55f417581be08c42da85870b1616141d1908b02be152c0ba8ad5030a28b20bac927055e0324070910f12ca01146b981752a8a422c37085b307c6153438681b713322edc0c289b08a830d2c94e42318a8208c406f854ba55e061c9fc423181be422c1288063055e03242a082310a96291c5208a5514a2290c5258289094a16842db867508b62bd44248a57147e21bc2ce86c5255a1a4c46f454b81be422c15780c9115616cc2a0876101be0944031898715b9037e06f86ed0462037c2a5851d1006581a2a5c85d0fa22e1c1188b8116b208c49d740dfa39615bc3e88b870a820abc3d784dd078a474c06f9539118616cc3ae854b140a45aa2a5c5b3096d037e15787af09ba472c2b783c502e6474c2d9854b01bd1ebe2a082310de72d1c0c489a48a830abc1cc8541019255144b487af11724a746f491b528e2018c379870d154a2b9453f8a6d15ba1c141428d688f5f25a42a0839907be16cc166854d0f5e1d647d547af87320f7c2d9854d059a1b8415780c92a8a1cdc60b946523da03844b287af0e1a04944a4804507c606dc4cc8185176e26da4ccd2ab1f5125a62a0823112d251c44c7c06314b125a62a082310eed15061cc82af0696263c1188969055e52544cc854092d30d2c1cc82af12d2263e94e84dc92d308c45c38b8090bb08c458643d595c629f45358af5158908c64c7823102ca31dc0c08d671866350469484351a9509560bf8a028463263c0bd817f02ca0abc2d9823101920f54ab7947104a20b342a6896904a90f561de833d10ba0f52118caf9055e16cc4fa85410fa20d2c1cc817f046228724fac34b10ba0f624c7c98f030205ec5c38ab4931f0e940bd8165055e16cc5c380c92a8a16744fa929d236a308c4c792ad2ad2048c38693cb059a153404a901314ca4aac82b8167202d299656c864b14c927d65c389f495eb19d4252936b0b6d2ba60bf89cc829f152c0a741af87460d340d7801f26cd06be1a683a30546428c5c58997035e006256dd33518911a6e1a0869a959f14a46274ac98932352a42ed5a50eb904a644f87d12c4a2b4409440df8132026c06f42b98bfa217415c4ac187064922555c289050a26aa53bc4a515c9290e12885291bf528960ea90aa87c717542eb83e2943746ac35049278b361a4449349b58c9226d250cc6711cd92546b0d8aab12a2366245ec8bd0711270e924932e935b0a1c5c749a1808a07724c3c4e50e1a4aac2d9854d059a464a10ac21504cd0e1e919838704c925f666e898712f924ae2ce91e71d4d243eaa1890f0d621ad48bf490fa3121aec8c048bd870622f2343d3130a25178e14289cc870f098490592090c6e0e1a153c097078a08341d0892b00f20a9c2f14217896212645134175878a1a1c887885b2b3e05d2064c0c909ba085c4878a5909ca0b342d9854d236a25a6091870d154a03e4b05490f94b21f860c08ab48117022c53a421780c6085ca38817b0eed085e0c3817b15d2422c10b8b3a8fb33afc9ea478f96d6194458144938926351a12ad4710f1e37ea064c0c904aa21cc26e8b7502f605fc51887d929ba0e6456c9471285e2b3c560885315b51f665ba817b02fe28c43ec896916ea05ec0bf8a31170e1f6653b8ad928e22b0452e8ac88f1f05ec56e40c984aa21cc26e80c90fb108c61dc8155139a039444f820900b608c2064c90f0fc205fc22280c907322e1c44f805b147605fc0ec89a10f1e290a4d0c1d91396297451247e18fc2243e2228b1301911f8622280c9113e016c5c381d907321f8471c878f113226823f0cb7d13462db44d68b62846328f49c78735072e19e411847d984aa21cc3f087d902fe1f441a58b8715ea286450d89c3121e1e3a57ac0e515ea227a556c8b302951f663f082550fb227d60bd817f13111f8626e87e10fa22d624cccb7f161a23c45b2493796ca1a645bf489783260542426c53516d51f8612a84dd0eee1f66a3882508f1f082413989370ca11dde4d2818514b108c644588930fb21eb414c952d046109563bb8e0310e613743c787e1109a060444794dd170e227c582825516e5213610b818114a11f8670187770f1e1f844478b871ab253746158d4d086a35123f0c21715591e3e3bb8e0309ba2d440c08d3884ab016c12a47778eee06043bb85a51c0613740bf8251074603940ad878f112e26641d1825101ca056c5c3961913ea1f84401885f0a3a0434093814b093e0c4c1a6845b0b6e2e1461488470c9e1b8c9f247e180b626fc4fd93910cf214d444a884d0fc1225e1d1825101ca056cb0c89f51a6e27dc29a86e329ba217c612810d1a4e07d40a5889106260d343b887330c9e2ee23c7c3a304a203940ad805b170e280469f8d5329ba049c24f926b108a20248dd8953280d1dde6088e0310e613740c48e530f1e56e412883a301ca056c44b8777133301d40ec4777874603940ad805b0762) (ReplayFast.packedGroup 6 0x13642b1845308a2089c3ae9147251e423a33bc26900ba041c60b91ed01a6016c33b812684d30174030810701be2cec6618d3f0b4a0e4c5408c1723da586469b8d2901a644b409386e90ece2ee41348cfd06360a6c16087cb104a24b42db47678dd20cc43278767178d1bce374831b110919de2718d548cdb2654a7b8b3c8c4705fc4fc4527893e149a2d1c9fb02fe2cfa2bbcb4502fe2802293c52708b515b633c93f480bb060402e86ec898b07c47ca405d8302041c02e86f28907043c6ba405d8302041c2bb805d0906049c6908b5a8907041c262805d28ce22544128893101a19e430d812680bb15dc2d184c500c2041c06f86f72a6e2db4374812707de01749d98f7c80bb127c46785890172020c5b184390906210c422922d1012207c2b6931f0c460172328d28728cd186e24f858907de30dc2af84508b47060460b91ed00b6034c262810716de14365a684e38b12127c1f7853309c621142db855f0aba1432271c809103e37c2262c18100c2041c5ac4493914e09521c5d12d182d09561d7941c833f19cc6d740bb868e4eaa030c061033e095408380ba833f041c0c080bb8de60186afa8d2b01ba01dc0838061071630a46c78c231862037c6039403112a209432880bb2606309c6178499033d10263759403250a138a1c5c38b0812308c030810701be13142d1819f024e2b24249419f80c2067c0838d8f276a049a2d1cccb0cda3312262d60d1ac63524641894d0c35067e0cf8c7a871734ac06e95f500ee0e2a204cc2300c2041c6c78d2b01ba57d403b80df16422bf459f8b45167a500c44a88250ca202ec9818b0f11e22d0a1c5d303017101860c08c23020e037c0308afb16122c045858b030b4612646ff907880c3041c61181811afe53441c58d2b01ba034cafa807701be02e404193030b6a131403084090cee1bac196900c8cef2cac592866d91e221ca328c48919ad13160c08b6316fa2c742d1849907621a6443487b92a6e203a204cb6b16b623c458a406181be19443a1878f0dd62caa02ec4390dd20fbc4a98d7d0812114426c806100ba03543b4866d0cee131441d46ed820e2c32349d60510d9186e1dc827309e22ddc54f4577820e15da2dac96d163513c62d184f08b03168c660457781be2cba246c0df18290f8e2938b16842f2ce43ea419f9852350c4788d50820f085c1f1819f09ba041c6e98c571b6632942c582710b46126c3b281970d250f8e8f6805b182e034c0cf84dd020e123465283e30dc21a4c9fe88c287c7085c083819f194a315c13891ed182e12342d985290312379c6aa4217820e12345174213894e33fa0cfc48d020e034406f80ff145e374c62b8db329ee368a07fc21301a357d406880ff11ea090a068c3c512ca05c406e896b0aee0342083c48d020e085c0cf94e123ae37d46a08a031866321485988991acd067e10b8107091a1b842d0851f033e13741f18587140a16dc83c8845147a31a46d78dc51012017c4a98d9287c7123408382170dc2305c069819f09ba147c1b7c5a10b0e2814114c8df0b6d067e28f85a10b0e037c50285b7108621143d4821307c641e46b38a3d18d236bc6e2839d19160e4c02f843917ee0a0c0ce822906de0dc40cf43e381be30546728ce1086a33e2109c3c50e6e305c2ce890d075654141098da0842f041c24683e30dc2475c6fa93fd216613740c483c7042e28f21f1c3c7020e161c24685a10a3e16d450285b7108a46ec1f1818921b10f8e28f85870b4228142db8845103e305c0698e7a842f27644eb960313e5041e2c3848d01be166c083821709ca53848e993fd0dda34a49e68a031866352c1ba8d030dd20e4c24d815f05360c6c2db80d30ee5085e083848d0b36161c06f86e111d64e24261884f09ba085c1f185812696034c1fb8dc51cf6126c45d43e3947a22ac501421781be213c26e8587182e034c10b83e3108a28e42db43e3903e39ea10bc5871cf628ec40f82171c15041e246859b0b0e041c8e98df527fa0dd426e815f02c2034c02d83e3031228f44f986eb0c350f8e0c489cd13b21fb44f94107878e12342c386e111d64e2408384dd07c6034c60b88290762062451e89d711b50f8e1f183b116cd0f8e06f8a97078e161c0c489d7065a39ecb0483ca820f12349c486e12bea22fc08385b50f5e06241f189f291574d2c42ec0d307ed213e49488bf1406333c2c0cd670b02352a414c9d9193e160465c47af831228f22dac0df13a1041e55d8107128d12363d7848d100e1e2c20685b48f5f037c42e86f7091a201c3c593890f5e31746ee8db9086a36923d7c7af09ba201c414884f1a9637141f185db1a25213e45587af09ba201c06f884f1bee359c374839d23fa1eac7258bf6905335046248daf1b360f8c2ed882891571ebc403878b115632b242ec48d0f5e13743c58807182e51948f680d301ba01947558243266e161c6ad8d4112d2352a246c78b100e123442e8dd318ae36cc6d193890869230e62b87ed1a2d12363d784dd0f16201c2468acf10ba213c626448d91861ebc26e878b100e2174475938904de0ec42c38971091a236c6e2448d8b0e12324b8c8db1b5d25a624188dfa67239ea461c7af0f16201c42e88ab193232449138caa9157327c64b8b93197121761e3880701be16cc11b484f98d237dc62448299a2210d469247ed841209bc1c6831514c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c14489c48c371d544c2828714f5073e1a38aa317fe042c0e7425184a2076402e444d889a23722f4c20d1af11696a3881f68b4718cc1864587a0223fa427690068aef09fc14582911705149e25884a716a913461f78650894b4b7c9f8815c83d7409c81281eb205112663828d0282db49349ec804302d9119e121816e87ab4934166c04301710a9e2b78160842f065c10b84dd153207dc15380de842f085c0cb8ae5159a162c2d084990ec9085e0fb8197042d08de61181f6842f308c57341f7832e09440318add0b66085c3ac819700c6134436e80c9153207dc0cb80630b66085c3ac84d10dba2b1c1ce8237114214d403184670b4a14a41ea8a770ec908de0cb806303ee085c064825125561c342d986f7059a153422986e5231d085e0cb825100c62b7426881f700c6065ca1780df046e23245638a9915ca2a942c484a5042d08de0cb81f7285e16940318ac715ca29fc5368589046d13460cb80630fc207da11bc52915e907de11b8527032e094426888fd1bd2503c2b781f71d364d2c06f92bc89a3065c1df80c90bd20e7439b8c17285e4aa43cd88ed0cc6478211bc527032e094411b88fd012e37a42b7940d27f63a6c06f92bd182e134211bc1970192018c267823704a2018c2d982cd0a9a1d7437b91910dca2b9a11bc197019216cca1782368a4f065c4c744d1832e018c5738ac7032e018c1288a7f15ba149c55e44cf8192137452244ab864232fa226c5a10ec907a673883c92c5d065e02e85b3032e07a43ac8409a7c648bc1bf8e9483d350bc02e419780ba150c2bb942f27f653744e08585032e102422685a503d235446b18d3d280622544128c371a5d07a62d2815500ba50bc03a94dd13824fec2c283a702b6102406984ab094a07a426795c7111622549168825108239142db44cf894a16946a48d53120a21020f4c4a5190631ec39a86712b8e07a44458893101a133c63c44ab8b4a34fc69b84ab1a4d11362a1857700ba50bc1d38197168a2cec5d88b428813330c5908ccd1996331c4398cc50ce216940aa84a50872210440a8809237613446f9419780ba01d41d3815b01a62704a6e942f0aee150c2d981810b0e065c5be8b6b16aa1bac42687630dee10240f4844d1fc9065e02e942f29ba27041d3858703024fec2c285a30c362e0413e81968c372c544298b1c8b472d5c588936304fa236a2c3c18116462cac596887310622c9210bc5a50a52085c1db4581872251622bbc57300b912ae25593b48a8746cc02e44098b1e1022293c5a10a4d13ce29884f285970e6416543f38b1e0fca29fc58f28b914d66828f408427084c50a45338dca3762271c5890b0109561c68254835f03940d744ad92fa02f21efc39d07bd127e1c68788847708ec703448d9c462ada233d2d70179116e4398c6a81930abc06440638256018a1f1c467238109a61ca928a83eb483c28b40f58b420f8a02ec0f500ba315a083c49f024d017602e810701ea2ba202ec26901be1bdc0fa80f500ba51c42d986e90d1a1d6456d91a484d301748f6805b182e034ca3880f51892138c62041f581ea1232083c6ed01eb03d40bf81f5020e2dba07ac0f5145e07d6083812703ea05fc06f845b03ea12b402e81070a6a1ba429f80d32696594c2cd805b04d2157c5c087c916b109a629985870b6e41e4422826916ad14fe29981e9170114d62c38b2d072e307444a88250f1a2c920f4c1e920f108a62c385a10451116e0fa817f03ea017408385870a66037c5978b7f08b6305c0698767109221bc256839d16fe2bdc145864919161b1c286c937163d07d607a8a1301ea14d408380df0a7e14340fa85a5144641e451e41f58b0e27a443c81f5112a20943c689e08a7f03d408380df134a27ac50385350b4a305c06985870b6e2114423881f0ee21d9c73d8a3114761ba460b80d323da016c2718649194e1ca4189831b0dfa287460b80dd23da227445189b7039e27ca286c991134634844cd445588aa3f5c1128fd088ab420c6f590e088a30ab442a4435912e054a1f5d1f71d4d03d629f83eb00ba041c06f85b328e21a343ac93e3155211542d284510a1a10d432c80f4886b10d45fa450d8b661d6432c8bf701eb067407a908688a3041c06f812708a22c5c67b445199ea114466f44558b661d645978b59170219e47168af6886b2e645eb43eb886a169402e80df28e22a0460b91ed01a6016c2868543081a15dc1f584551ba2138c6c844558b6e2114404867515ea11545f283ef179d15de6d18d710ece2f5a2a1d1ed182e44b41a781fd040a0744684450da8e233ac67084e319b110d602e839f020e037ca388c1723da2cbc069805b16b214345b591110869116e2788b6488a7374c3798d2488a316245cc8af5175510d61c985890cea129457a85430b6e2114404881f08ae158c61a8b1519162bba030c331033a192c83e93e1223d017602e8061186509a61f7958480c30174083826900c214d42d14061820e017413484530aee018422884350c4619b2229c06100ba09a48f68107182e11442d180d300b6138c0934451967605fc4fb426980ba041c1348451024e34a4a338893101a225441286790c36127c22d85a5167d1146134805d00c2041c06f81271986348469a4269820e017433b8b450b4a09a42c480df0b66049c4a6849f0b6e2114404881f1aa633341f786e90dee) (ReplayFast.packedGroup 6 0x2754514832d0de639344f882751366028c51083472005082e02e8087010a326a0ecc05d2b6105fe06481d902fe082c587940904262c52105c17f03b2082c064940901a607dc652420b82fe07640648c81041639dc5fc874106d6222c5cb87cf076e31bc1a38c7b0e82224c3d686730dca1cf415781f70dee034c85b906d056a08b2105c21718f505fe0ec817f0416502406980c903ee2dba105c17f041607640648b4304622bf43b78b3c8463165c1d3815f04262cfa0bfc20b03b205fc0648237019208c4a0480d327be016c0fb8c5704121b948334231846208de6e88213281108c68d9940901a607dc1ae8da282ff082c04281d9019208c473b817e8463085c6aa42298ce619c461242178b2e0e9c0af821381a607da105c9d903b20324105940901a607dc517420b83b203244fd858f13fe165c41e81f71126034c3d6906d02be016c1d38e77137e082444341d980ba032439e85f903b107de261852307ed076602e86e513fa267c5198a290de6500c29189f111220eec3b889211d3a26ca0dbc05d1965065e0be8b7a830b017451b40c9830a2e040cb817d0191065e51e8185819206144ec817d163d06160648197182e034c4d2827b07620e345b78b7f093e1ba43f187e90926470c916886f030a2d920cbc17d031328ec517832d093e1ba429187e70ee21ccc3248a12830b169c34c8089093a21a448f86c504a63344363820b090e1a5c2f8867d007a21840e24181a1ca052485c40c98192166c0c0839d244246cc9a580d301ba22740c28a3d18d22e0465c83b904e237940c493d71b8a1664692418980ba37945c08cb9010a374c6f182af0dee148c3748a7511b234945fb810b287217146c984af0146403a0c2c59b26960374afa81850eae0fd468c888107b1061e6e18a27095e35da0c2c05d1b9a176c0314181819246cc501932d168e3214042817f9aca028c05288ef1ff505ee68e80f5810a29d206fc05d1b7d032606480f502f6028c2d38b81197236bc6f28dd30a2a02940aa872f01bd05ee051851502f61d5c770417b80ba029425d8de1146e4b0c659417580ba358207ac0a30b4e2d1c6428d551a82359428a80a502aa23bc06fc4c30b1a10e448f8e17107103266d98d4b0bb62d943798d1280c7017468f86f316f5017606f80c903ee017403181870302296456e8237211634ac9fe8ae71532034c56b8aa51d1e14fa06fc0c900ba018c0c38181042e2962064c06303121cec02ec0c900c606240cb805d030229244d240c981be032426e80630312065c02e81d9146246cc5178a0502e9037e06484dd00c606240cb805d03b228c451e8c172366034c504836f145d03260318189032e37b2031c0df019203d40314107808a386a07ac73d11c5018e0648229046222e46ad80df020e018c8d98d65186603d46994107820e2ad2064c1b701be041c06485a5030a289c91b81b70b4a037c08380c9030a1cf40bd83df11ba43f447084dc82f703240bd85a50eed03260bf85a507be23cc39e88dd0192162c4c48213159905fe2d287fc81930324267817f12e906de11881f72366037c39e81b7190908c608392ae8453041c8e8421389361d92083c2f1032e037c39e805d03b223742b091b3020e08a426e836501a608c4109858b032e1cf402e81d908990d761ae8db286cb0d94b29410780ba46cc06f810702fe149c0bf805d23662d640bf840d16dd041e02e91b3032e2874083805d2366065c50e8197145e037c206c05d032e1cf40ec957511b90bc606f805d081a2924178817f168d103602e91b3032e1cf40ec88dd05e205fc5a38d551a821374253817486c7112439f42f1832e280a128c37502e108a6524805c81bf0bc40bf8185015216cc06f8d671bca2b9c5c086eb0962150c1ef8cb9014a2bac6d78dd30976371447586e10e5e252c2618e8508723a0c41c40df85e205fc05484e301be1b8412883df0a861dda06fc2f1182e034c0c280df05e2147c2718185015216cc11484ad097613942d9870d255614a42a69168845316842728c1701a602a402e8b87081a4e242788a491ada281426e85b7108648b41b1852b04523742295c4e52712168420685b7108e1dc438282290a6e2f921b1cd2306c63442278c4e5271205fc278451f982e034c0c2851f01bf150c8d98ae50a52037c2588a9904522b5a28fc4e30b4247b402d817f030a02a42ed84ad15ca29642948ac70b122b342db8843108a48b4404894b0de22a1c33a872914fd13c65b7852704522cba271c17f030a02a46b28ab5168e0174524854303b235546a58c851a821b8428f84e31026252a178c78f05e21e3411b82f18b421e243d78a3d1476305c50380d30f722624031852b01e646cc06f8a8113d6289c4b7833305e213c42ab84f310661e1e3c3814085e30ccc079852b1086211c3e7877105e214dca4281bd2ba226da3dccc1701a613945c39389145e08a44f547898f121e3e3c78a0314620f7c12889a50a8654623d7cd030b4a27ca3c4c7890f1f08dc3c6c5a51acd1e2651e8a03140e1e244f58b87115203223c4c529182e034c1148a2e8ee71cdc8854769850e319a3b3c293051227323aac9b705262fd2394ce130e6e519448989648ddb03941a09367003e4a4a375d3c100b90f7ea7083de8cef2fd4336c69917b505d62d081748ca30de496d46238c4628ac1438c528c47)) (q (ReplayFast.packedGroup 6 0x9ac0be8a3a84d7053c196806304d641b48f6875b0dee374c155c6e90a4646440a4912884d7053c10b814f03aa0ecc196838d0dd2148c3b383cb0fce1dc461d873312421bf4320864904d61d6c37b8bf7068e1c72135c063150202ec5e741d5810a0f04031859709ca0e9c106923b02be073c06982170dd2075414c81e307121d6c37b8eac842f05f451741d587660cb41c686e905821f143f283cb07ce1d520a7cd55029e1ba42918d6723da018c60b80dd1502519404284e50176075444e81d3042e05245db8bc2842f0f044cb895f07060aac99e803483ab018c54080bb182e03741d58737010a0f042cb84e52a064dbca8285ab237e098417a873900a64cf40ea84cd0b060f842dd9183275a1a8205dc08509ca428c1a38217113a265c4af88f70175085e04281c907560f042cb950326de09ac90492730175053e03180850d1e48ec6aa86e91ace13940e781d300260f041d3820d0e72158401a9209029e1be471b8bc2839f0f04ae7925d039d084e2d481550e6a2a52031c0630819060602e8de281ff01745f8406380ba018c39e80ff0dee1a54042839d19160b9c3d5818104260bc4068859b06c64d2c06982170506390a178c05d0e7a1a5410986f70d1a36a48448cef033a43cc14589b280c70b9c0c0808501fe0ef417880d100c50da602e8b7a80c701740318dcc86c701744f88a290de6267a178c05d05e216acaff42f1a97e1d641168c1685cf060404280ff073a322c1de820d123a50c48fc94bf071208343ac8b9b182d085e02e81f717bd084e02e839518be2e346288523090a30720c0c5db01fd05ee374852311b1017e143867900be0da4a33416380ba318a07fc17501fe0214372816300ba1cf43b18199146603444cf83b311ae46cc4e3416380ba1cf43b181991466285c3388a210976123cad1414f837200a4071816281ff01740428197149203fc6f140f58fa60952064c49d00be19d42c68e6d1c5620441b887b116b902160648085187231b40428c390192053c4f58c131872176c5978ceb01ea32fa0a7c085187203240a793e7030205ec6758cd5197d06060bd80c9010a053c109827b187233e4272808527ce03243868c39182e33ac65f85230e0a0c840c04213987227aa0bdc085019205ea0a7c0850192053c0bd8085019230e40c4c17d165d05ee61c8cce829f021461c80c913d504a694283f2820b01745bc818905cd021602e80c9010a116c4ea8b87113e472c658856f1942041458c8abb18e23354ac68c7e820b01745c38cb119421b8c2918735239616143e88c93113e016c0aa85a902fa31fc2ed8c7114ea20b496380ad105656148dd8362810b03240428105077e47ec206410589ca032404281050e1a0764094873d0eba053c0ba827b21fd053e02e89fd042628a2094c05d019210345c38de2820b017455d856f239633ca042c05d1b9a0324226810502f613940c280850252053a042c05d06960394272870d03b247ec1be83e929b202145998e5715e1021602e808514ea347a0bdc05d05e2339a082c17b06de085c082417b80ba0fdc1788b8716f205ec51a444d8bb6065e02e8175032e0612206c05d19e50dbe02e836e87ef01746738b871b950dbe1b783eb02fa2da21f5c05d14510dbe02e8d4e85e301744f28cbd01ea2ca2173c05d1abe2e1c664421780ba084c0be8b332a3e2b0a109c05d19aa27c20c4c17d1469041602e8b4113fa03d468040c984263294109836f020a03240c4821727ce0b9c06982f104f62b2a1efd6470ce619c4621436f8192085c6098d550427032410b818904260b9a1b2d2ed02e20bbe1ba950285cf165c2d7906d12ae057a082c0c90312085c2cb8c1327ce16bc39e82af074e1a3c2b0815f00220414aad80d308ce0eb4020804305ce0bbc517827b05e30e5437284931a2d0bbe469827b12de0cb473942e789ca1c3437b91ad093242a482f916109d2463c0a48cfb05ce449a174c05d1a3d094e02e8d0d1132306a0c4c2531972032410b8c1327ce094c0c48c1701a632141c68ca5196e31cc37482930925094e0c4821704a60ba413d80c927ce0294272870d1a4a1cbc25442e984f603249f384e50e1a16bc1578c1723da519406e82ef113a01b405283dd020a119c020804306ba0ba4178435da3da305c06e889d28ca16bc0368467008246cc5408c1327ce0d4c0a481ff25a2342423683ea85e3139438682af05e2342c8fb8a712c5d0bbe0648c1701ba47b41d587370b2e16bc27282ef2166541497680530b0624ac5e484cc85df305c06e946523da1cdc13d859727ce16bc15784e50d1e478c0358105014a110c23385830082010c26686d10762139438682f105360c54174825502921f8c3d987cf0e0a0bbc27490ce85e3348c689832d0d323a1a129c21704a6062215ac75b0dee46b48d4425381924f9c272870d182612647ac827f1ac908de33a81688463017472c42178312139410b422da3da0eac2ce8db4842f01740cc80a52b7a1d842ed870d03b23f020c4c9d9031203240c28c13140505fe04188688193085c116817f01924d54912832d1c9a2dba116c17f02fa085e10b80c902fe4d542cb832d078e28bc0fb8e4d01a647944eb421780ba05fc06483952a4a085c58c899f04f60cb446d927f0ab21f8c9168b4916be02242f24217819205fc0be805d055e1cf437b86952a4a) (q (ReplayFast.packedGroup 6 0x47247288075036202f410695cf076e3a5c11e838903f60aa40758c208867239c0c243f7841a576c8f843e98b2e472c06443e7880e12548a643e181ba323442f43b78c064d0a1d6c27904ea27fa1c9d29f0cb10e0e1ba9378839f073c7ab43718152021401a834d01ca1b8444f8561054b01ac55641b1810a0fa415281b086df38ec11182251f990dae2cb94ea83d307a4093435d8b2610ca18dc8ad2a2a127a177c0350dc2475c17791d2858f01746078c61280631420ccd1ad10f205f4094c129164e1b8c59641298dca0b1a064c1990b2e00d437080c90251090612091830da6447c38f919c84831b6c42b86d3230a1c94890422da9163102064c0350dc206642d685970e6e529404291ed28ca498c2c184c70982016c60b80d30a920eac244835d0482190444d86f9229219a423693cb090608b41d6836b01920c6c149876886370c6c19684aa86bb00d437081990a9202148eb810921660d740a8424183320eac120914923da165c01a86e10ef6529218dca9707961fa443786c902fa2dfa120c199182e0c6c0a183ab23da165c01a86e10b5a1cdca52808528ca498c2c184c70c3e034c54085490b921b6c3a491f7275a0e0c1c9868705c61a841db837104820dbc6b286491f4214e46aa43b78d9a049c05585391db23b6c31186b11aa10dc61db86cd06e2049c0be853916d50ede6b28d551a8234cc61983ef0cea1c8a1c9cc170b2e00d437094a523da03742d68549068e1a8425c8241113a2544021804904ca26a4a938bc31ea205f431a438383324eb48fb80350dc215242d68597182e0c6c0a183ab23da1cdca52808528ca498c2c184c70c3e0374540838306a617d4343437186e2049a1c1c597006a1b84a5285ad0a920d1c35084b9048222744a88043009209944d48f512a4e26d21b8c6491ea10dbe54b817d166e124c59740c9968e333c6aa8d41186635946a5839301910dae50189cd143a28ec4f586a3145d0c6e0cc8597006a1b84a52854902a2228c25c419983320c6c02e836a86371d740ccc1990ec234c48fb8d088333017418d819906d71bdc34a8fc686c7166c44e80190ca2058218dc75d033302143b0805d07ba16ac0cc8a111af6283217ac46b27650bc602e950c85cf017437b8874856b0174616959d13f90ab602e8d8c83133d840578ecc810b034448e80350dc253841d38085041a0ef464585db286247e403588b3031217a41de86d924160ab49038e64855b52fc3ac838912ce305a0c4c0d1010a50c48ff80350dc215240a48c170eb102168d980350dc206242cb808484d709ac5f186e5174d09ae37186e91755085e06e81030299078e05a80ab201d074602e81e517e1073e0558edc8313017406881890d2a1bdc3ac93e3039d062602e80d1006a1b8450f8189287207420c4c05d01a2305c0a485db0312074628c86592b7a02947d74189a36600d437091ed182e03745ff84bf118a287ca7092e501460294025818903a234240938fff016a58ba0ead05b02ce40620e7c05d0a3219647d841af9fea02b4856418980ba275450b8a33133e39f451041298b5a1524a5340d1806a1b8403185972366021625c94a480c7017472c818480c301740cc4035806a0e8c0428541006a30e404284e500c20344094806282f71fac1e54129835e24f2068c061006a30e41d1808509ca0834376806383b21c343ae8fc880c32e1c01ac08500c601840688035236605eca0480d319f2305467585230252560201ac08500c603441ce817b1916018401a89eb175a33e46708cf7182a192c2ee4035810a018c068839d077a502406e80e327be08342ed803524160ab495340d1831202140688061165e085c0be806113d506260308063010a075410b81cf0eb6078c1358188839f0184031808518fa073a10bc061199d078e18789e913be279c4dd89dd1d260a248de907483ab0184031808511f2333c0e7c18913d502ee2c784d080c302ec042806302f650240698c1300c2073c1ca86e503ee345c5b7829b06361f0c1db41cf88a62e020bdd40901ba038c1de875729260fd4a3d9431278a220468c4061a812034c1ce8c8b293e3abc1a286f702f61b940fb8dd117ca018462b417b9bca2fdc6e9817b18d102ee042806303c61cf43ad826b03aa02ec10b8705039e2cda135c0d11281073e2cb81cf1a2d085e27280bb0e1a078c39e875b0dca1bdc8d441e383aa139405d870d00c6021419681e30eb6085c6928705225640845c0421782fa28f20f1c08518fa078c59b89a5042e0a4c5bf4217829e2dba0f1c1e30de6085a0f1c17d13e5075605d849909ca1c340318085056a31f45a38d030de635520e7c3b3065a33540fb8e4d1a46034c0be828902be0e9c4de414f8a9634b412a40bb829e018c05d873d0dee1d6c9f3832d0dca44a41a381cf16fe2dbca69927d05cd073e0a7817d147602ec372814f02fa0ecc19681d5253627320a7c06301761cf437b875b235a02146b28597029e1cf46198d550ce60dac0fb91a51786034c34690a3068e41b40af889d06ee265a0a7c3a702be034c0fb8d548177018c9f3826b16fe09ac0a7806327ce073c5c08c1723da2a0406980bb161a2bdc0bd8b6e839f02141e093e70b2e13941d3820d247646cc0af81cf01a62dbc19686e905ce21f43e2881f2bf639ec14c858d03c62d5a173c5230dd2248457b426b829e) (ReplayFast.packedGroup 6 0x81e9c18aff0ce62d5a0ebc69d16a905ae4e49493030903c607880f31669041e57b8177136d037e1ce859d0ea250249ed80272c4a4aa444080350b9216b437040cda7e61cfa04dc27f04e2147a02ac6e30a5501469af80510fb6304c3ac4051819a0efc02a85f90dc200d402894192a0205ac04d8c13030a058c0db827101be022476540cd8136015402885f90dc200d41df8c13266e05c42b7921f2576010415489250626150c0db82e902c609c40798e1f1c4203348db840d03b211f2066c71d1dfd026e02885f90dc200d41df839d01363a6c03d82a702e1026e1df839d07a217e43708035236602f40288c130136076438682e901e63c5204dc39d077e014404d806b0bf21b8401a91b3017a015460981070326232c01f934b0ab2124c5ff85850d921b1c06683eb076a081c11a852504d215841a481d7095a15345db410780a217e4370803500aa304c9af82a903b21c341b18a6280ab01441df839d00aa47fc106809b00f601ac066896517fe216c08342a9982617e40c2411780c2061202ac051077e0e7449280550137058431c856f2ab5015602885f90dc200d4609809b004e01540708965283212340c240558bf21b8401a892500a20d5c04d8027182601549938a8101d615340ec870d266e005c066825903fe283c7d48f1509d23e3a04dc0510bf21b8401a934b1182166c4a4405580a2304c0ec870d0d2a1bdc7e24051982610cc60985f9030a304c02a91b302c6304c2fc86e1006a014499b83bf02e201548d9809b00ba150c2b7921f009e02840208e47014a06dc06f840d0ede0604540865506861efc07f409b80aa46cc0289337077e05c42b7921f009e230401385f90dc200d4609839d10b61b9c06682a901c2096418892df26be15343ac88230b4a17ac6c095270a82126c14586d080ab014499b83bf02e215bc90f804f1182009c2fc839d2a06015442d820d0199015660983bf02e212ec1ce93370ade540c90f80a500ba575404d867d0c3e127c2478f9880a317e43708035077e0e7408b80552aee15bc2bd921f2696009c48c805107120bdc1e840558bf21b8401a8111022e24e405e8c13119601542a68d811c660cf43694055822e232c2fc86e1006a044449c80bd18260e740c981610aea1bac02a892e8dd736042a686d38d2a1bdc7d345f98bf24d7a31cc15b02c2496484d45f9982617c6048875886c7304c3ac80a500ba024460b88cb28ca47b425d80c706c64734a7d91b308d6561c022870d1f763a9c80f914322ba429487c82d71c1a4232246c24312aa304c2a685f10ade487c0c9848d0d9917c61df957707ca05c22d2cbb701fd1566054806b077e3a649a540cd877e0e742ac957702e203341f283890aea4d2a2acc3bf073a15bc2bd879b2695026e03f80a900d60efc03d86390dc200d41ce8bff2ab615ec25d84910ab2083404d8e09117a25922acc0a500ba3e62248d2c1094e12442414371814a3872129c1750ab21b4c37986f106421b240be8371170e169401a87d10be21b841298df50bf115660ba873b06261d5437580bd09360cb42ac82a314a62a9c493475582ea1d54196840c8eab0c4c3a0c03501ca1b84087814a8e770ce40ba405580aa53ca39cc0910ec51c268ba93588ccf45bc86a86b70d7e46522a3cfd51e4d0cfe21687ef106a151a0edc737074a53cc1e185af0b2a0a8c2f385df0cc6199c384962d0b06479c266830b2156004c19f81da8e5f0f043838a2481171cbc6b28dd11b8637e45bf8ddb115e0ef41dd8cb70116348a397c51d074a1d4436d922b0cd216b42e584df891212e42778d471aa234f4697858d07de513c405882109be034c1b5472998260fa202ec05d2b791c8e02e8a848e3b0174ac7409180ba024205ec05d0179146602e85188d2b017434a46f980ba36a2379c05d2b751bc602e8aa08ddb0174a7e46eb80ba2aba36cc05d2a111b4e02e8bb28da3017453c46c980ba27c2363c05d13a91b1602e8c008d2f017458c468f80ba32c2343c05d12b519f602e8a328ca301746ef463580ba27f2311c05d1b2d187e02e8a168a8f01742a345f980ba31c22fac05d1a1917c602e8d1c8bd301746ce45e580ba34522eec05d194116de02e8dcc8b6701746ea45ab80ba2d4a2d2c05d1665168602e8d3a8b3301746ae458b80ba303a2c4c05d19b5158602e89e48ab30174549455780ba339a2a5c05d19e1150e02e8ae08a83017456f453f80ba271a295c05d18c114a602e8b068a4f0174622451f80ba317a278c05d18a1138e02e8ba889bb01745c644d180ba2fba267c05d17bd12fe02e8bd0896301745f644ad80ba26ca255c05d1b79129e02e8dba893f0174510449b80ba260a249c05d1469121e02e8cae890b017463f448380ba369a233c05d1b91116e02e8b5e88a70174671444d80ba2de2219c05d1bc10fde02e8daa85f3483490741b1aafe29c20c6c18d2b9e0e9c1fb4099813244720c6c65f00ea1fec02781b1123206320d8c8c900ea0be432f81b10ff6573c0e483c10866216c92e8c588867017405e843300ba02f40c192b08867280c0bc89a4876f1d6ca04875885f30f040e4865f0ff6013c8e48e51074e01d40d895cf1bae1b9c9fe875b076e0be4a8994e885f3017432f87fb009e47241d3820d00ea007c950804325b20be428d85ad08650ede02e83a70782072432f87fb009e)))) (q (q (ReplayFast.packedGroup 6 0xf7e9ee8af287230ddc2128fa086ef282c21784231f0d071e0e38d6486db15c49c24361867245c2160c2c124290d7618e92dd15150b9e820910684db09b47ff8e29213908be1178bea858304ec7738ef503ce3b9215fc58f20e50aae05d8dda84db3ffc7bb841d1f0d084e05d8d8283ef468c8cd86b922f5071e4778c84837f3aac976417ba2fa467ca59914681ab4374a52408b886606fc0bd80d502ee28ec0bc8dad09de355c69785971a0a16b46a885c9185e022c29d856d1ace1b8c26f41bf82f605e406a81c71cba348c077817714760e64a058e6103ee16cc5f48ca91a0a36dc2058c5b037e0afa0fbc17b02f203540e3817714760e64a058e6103ee165c21941f79b5a487c9fd805b26e202441f384b1090e119c37c851f0b22082413693bc838f16646ab859726e105ee0bc8d6502ee28ec2f884ef038e05ec0b28177147617c43ab91b51a4603bc1a484ef1a0a1a3409383730cb208d4829904d085641620bdc177147617c43ab91b51a4603bc0bd84ef038f50249ef8193017d05ee1938d050d1a08d482240d582ee28ec0bc8dad01aa17c46b28dd10eae14946f294091a0a034c1f988211122519c63340d582ee28ec0bc8dd101aa35941f394270b2e022c6f240d59b5a164439a85a902f2055406a859906d6034c6a384390dc6071a06acdad1cba348c2c887350b52055441684391b8502ee21980d503ee1474054817b078e084c6e880bb23da305c1f08b7e8177130c054817b01ee33dc68282ab01764f9c6918cd51bc902ee5848b4b16fa02ec5aa42ab900e34ac42e8b7c842702f452a89ed18461d6a0fbc0d5086602a40bd83c716fe38643ad91ed182e0f841ae40d5815205ec0aa85a901aa07dc07b8c23182e33dc0698dad1ba20cb41c684c30dd216346e191d90872207441388370eea0db416041f79bca035407b82ab1a0a0f1c1c88cf7065a0b9c34686e50b2e0ecc37b83610986148c72681f70b1e534c66a82131ce6034c4488d230dfa41b40af88210ee211641bb837509b21ccc185834725be0f7c6238b8f089207c484443df85022f4c21c8bd886c31b9419683b31b3e314c1ef8a89111a44946918281068e2f82173ccf70dca12cc69592d50dee05247b542ab81ee33dc05e8d2b01a607dc56940f79872422c05e40d58b5205542a080910ca21cd41c880d523961f442c2848308ce0d8421c84a681ab02443288391078e1d8c3438cf7065a1b9423382e70dee130c29181f71ce6163ca6980d504260aac8c886ff0e06224469581471042120c83084d9087a10ec07b83f082f705ec0bc8b7e82f728ec6e8843302f60f0c47d8b9519ee3f8c6f2417ba42e130c6919349196e3414633838f04de0c7c6e185a702f613ca1f3c0910ca10efe26480ea8637284425c416d8b5a152447f409786360efc1f388b902da025c048814f045a02fc05c84b508d61d6425443e781221d641f3431b81221d7c1f380910ebe025c048822d0a7e0c6c03b80b8890b43ec0b1827305121212254c5512c9d07668ad86bb22ad053e0a7809103b253846fa875f07cf1c8c0528fc283b3053c1f380910eb24f8c5df83d91d4214640ec43e7845a053c048875f0ae6201c18dc6f90d1a12d48bb84950942188a0ecc1d90cb246820a7c5750a924f9c116854d091a323490b80a5249a053c2a4870d04fa0f9c6dc831b187233b21f3c4a91a26101c1f385c522bd053e13e8699081615846d98cd5029e37146728595239515d611680510a9a123413e93e7242e039c38685750816158429695ac8aeb485c4a245618d32344a2acd6491e9d153602880e727ce0144246921711de02943868fc1093312646ad40e78a92039a116c2ad1a0a08b4156848d188208242a68d0b0a2e0ec413e8c232116364c66c8673149908b6620854d1a16145c1568051091a08b42b0875b23da016c2ac4561855a123428b827d242e029448090fa8ab30c840b4454d855a123428b83b104fa485c1e192cb1202020c2a68c4125a61edc3f493e7157a1c4419588fb19b1153668282ac8a2f014469942fd8b9a0bf42e340e7a7fa485c64691d70212039c539808f256e132400c8b7102a200b41a981ff27320be428b435d86ba02f229fc8fd0ade4fea25dc673072e0ebc144831f28ad12b664685af0b2e44b40718eab1795127e3249204893700ac060448d80a20a7690b829d194911f68f6875a853b11f490b8a87053a12349fe847d242e398c2498c7319720b8463644939cc6165c2d7873718464aa43b9933b23d9123690b8cac853b0a7490b8c9e853b1234249829d088a485c6478d05120630141449416853b124c2228439091e16342d384c3091a126c682873d0ce20a743468e7e89371234249891b242e32e42ca8c171a0a47b495680d3180a016c3518c6c892716bc24d817109264b2a24dd21706ea534464b4493a42e325c4f688cb0eb5123690b8c8488fb1e2c90b848d191a11f46478c9f192e32b49f383ef080e49346568c730e1a1924382915924be44ca23ed217195a327c646924d191e1254203847c891b485c652447da42e32b49f38c7309661c348a7444d8a56024429f43eb87be31521b1c17706d10d5e294867308990bde2ea959685530aa4601867919290aa6339867117f50a9e71a876a827b3c0c785813d1dc509a69238a1a846b2b6c0cfc2350cea067a11ad3951b59) (ReplayFast.packedGroup 6 0xb940288a59017a46cc53f93df00ee26242cb80870eae28449b88ae50dc2048c14580f92069021e05e91b314fe4f7c03b898900a229645738ae5051619cc129846d08d6039c566808708622a1c05180a50592406a218c051073a4f7ca0585c51ff24c942a04253817a46cc53f8ae704a629b4572867327be01dc4c4828b072e0144218954521ae2a64372923921b510c605e807713120a2c52c805b150e24243d391c308622b32223c67315c9094e56b858f27be02f403b8989236629fc14186e315ca19cc4994207817a46cc9ef8077073a2b945668989154a29fc24e820715ce19cc3b78a870dce29b4223886b2376560456b4207954a0eec5728acd27be02f403b8989093a46cc53f839d0eae56cc5408a1107a62a649cd8f2283af081c0eb405f82c60fdc129805f069602a424984870956569434744ab8866297425544878cf20d2c44f805b1132519c44995a5101a1774a9980e684a702a431c836880bf02a431c8493055e05d40be8105090e14a4129805e8c73124c01a88dd113e475c6fa89768c6b28ec26cc66721aa136486a86b30d7243c2311c61b156106be11c868a831306240d7461f832638ca2f5c28d0bd51496073859f06b614922fcca270d3227622f5c29104ee320213ac275051e328a153d30304c904c60a98e33017904be098812f054d173eae985ce8bb7032c06784d48b9f039c329841312a113560a684d482773be409d8fa48b67256422180570171169e93892668b4b3e9409a8f108b431924073413da3ee492a098c13d1ec604c47754599941e02fa2bdc52501cd005e00b8013014d15d6048875707b115ce21a80c08abb0a3c13e8ba08aa324ec07344a181ce196449d42ab8942039a09bc2ab093104be09781371de515367c981371e11152e32c826c8a8b02442494299853216542494541a182433420f90e08a7f58bc0734407880e039a26ec28b052213721b0c96f14610cde0b981711c82064c71743259c4a0c947e782231fc10c961108225210107b60f6833b066e0c9454d41ed86c207b2292cf611b0a3d721bbc37701cd145e90b84f7812e10ca136c26d01cd13d64a880e68927061424980510461124e0c28b8707df0da4198c1770a850b661f780e6855b13dc2ae84f4845719cc115421f86260cc41528ea905b1084e2a280e6824f1d5c508872681cf084c09382ad078e039c90b83e91426145c55e40e781ce049c15683c727fa342c19085251a0a1e2c731849306aa1bdc46a8e5f191e3364620821f1b2514961e382ad07d2284c0c18abc845b14948cf822d2351149629287150e42464a292d1a10e2e461a116c71b2321039e6c382ad045a00d4093805101ce34ca116cd87157a049c28b8051142634cc11680ba8a2f049c0c18516842734cc028812681cf08b41e380e70425135671880bc86470c8c65d432f865e276a204cd0501a1085622186650429078e0f18f5684af0e6c12b935d0c0613520f5c16703d50a9615280910eb21022152c91d010a00d4072889f06960a9437044098a4a10240c2452581523954042425984b233da22dc1830a85082e2e780bc8113082c34b808908b5148e1da818085e316c4993816e856b0bc415a40938b62024ca9f451f80a214a21dac0910309068607981a0843f0ed410f871087e30fc42cc45199e6e299c76444df86821d0226ad31112850e1e4e18386872325ec955437794160ddc1c88f84893f081497e81fc88cf4924925430388ce3ed212cc6e50dd2373a11dc261150609920cfc303077a1354b1e82590dfa51c49e188c904760c4c26f819f0dca08d493a88910ee2127c395419f89be232411d84d5073a46d43d5947106060ef4b1e868d18d22fdc0cf93c689bf13541de93c30626176ca3880bd060658f412c86fd09de36b46f283950dca16443a188910ee21cb428e8531250616b46ed4303a36a0ef426a963d19f246d467b83bd09aa58f412c86fd28e2176c9e188c904761a3418780bd06260c0c5d6864b182a137c142889120761dc409a873089ab02445e244b18962162a198c40d066203fa12cc4d5012209640c044d5877a58f412c8de509aa0d0c12c91b5077a58f428c86590dee147ca38823b0d1a0c3c7d6451f877a58f428c851f0dd23ec228fcbe3073a08ec3d5921918a914663248bcc89b3439c35790e8858b33dc579819d16110a662ca809084b3136436e84d5079e485c39e8343068a0c4c8da823b27be51c41db868d00de02f4069851919ee36b41ca86e50b2220f4a1e889105321e143e38771058a08d41e086f7257a03ac8798ea520ba0c443cd813504b21ccc8c5851f03e22bca28cc5190dca1cf426a9471068608ec34691b5046a1bdc7dc451f81a6147437b814102ce407228cc4d927be016ca38873d09aa0d0c11d91b5061e1464449880d19c216447368ce48a331354a388343047646d426fcce128ce305226cc6dd0e7a1d6226ac3c127850dbe1b78fd28963152c3398cf6895312a42588b9117a912c63398671171112a66d68b8f0cf22fca253c3c10f79121e2d0817d0b551216054889f0191120e312933288cf3ef422cc6ad1f8507de0fb91f30d5e1acc8cc44498b7e13f221ecf851ebe04dc78343f385362a3219fc4d5067d0fc604b82310c6908ae1d8820904561c421f3c05d014a12121f0c53d01990f7e1ef8bd883cf3b5c76481e71d8d)) (q (ReplayFast.packedGroup 6 0xa1e2108f5e84f710b420f915484df018c0db826f077a0eac64593c3182e052425e83dd094109be1f78184841351c403a88e483b71684066417f841a0f048e78fdc82e725cc51d91c51561044629d8a7f02e60fc455a81db15ce10dc52c817f0786150c2d780bd02e2556c08888fb113a2a6497b80d3088e14ca0b9c17313120fc455a829315c9076e21b8a5902fe0f0c5ca854282ff2b9421b8a5902fe076c1e283f1156a2a941d785430b5e02f40b888cb2366242c57384e914fd076e0b9898915ca0fc455a8a8704f649e44a2417f817a05fc8d98a7e82ff0fc455a817313120a1c21b8a590a862b945668def150e49e41b8417387622b9421b8a590a2e2a1c2768a7f04120fc455a826f071e150c05e89ed0966164c189817302fe1ed43db87a90fd21d6c4a7832d0e6e2a9454c93fd03b60e94151856508f253ca0b9c543086e29642d783f1156a05cc1e1832115490ec657285a10c3505fe57284ed14fe0fc455a843714b2145c54383b102fd186e1f8843714b2150c05e89ed0eb62ad42768a7f071e145c543826f24fe1f9c3b887e910de2b9425985932546147439986db15ae1ba454c82990cd249e4361417f82fe2b32276c543284202f221bc4370a7629fa21bc43715ce0fc455a83b30a862b940be898901ee13a646b8a98886f0fc455a843702fa262221bcc2301790fc60438542875b107c7a44323886e0ad61d68421085a43220cec285033a3c6a146c6230c3625e41458a6e813309c405480990dda24544d4409982ca026415a91b3017a060c1f8409982ca0a3413883c3013202a49fe888f016a02c40b288fb11a20de41c383230a5e0d6c2cf8f630b8a3dba191cebb0056149217cc2f9064613ac276900886473fac7f3428d86460a341488ab086474ba453442f9a016405c2748fee84e30c8c17c86c904e20d6217cc6cb04e219ec05e81770d7209dc47c82f88d9719ec05484b68d9302d47b0467b84e20d6435c807f064602c475a432384e207b218cc31d06462ebc18c8ba486474b7419142f985f20a4c1468af28c4f02ac05a8ed28c4b0e0c90845fb9f6a10b47c045599ef610b47d744359d6e3ae420f8ebc85f317ec5a1427189ba156412dc2f901561374312816501520e74a0493df0cce165c61c85b501ba021484c87570c4e16b413886f7077a0f440a18e051f4e3b74127950324b6096c49c846b1e863efc01986591efa52ec7d841b1a3f606c416d42f985f213741a78625086a4f7a17cc6c9069e02ac31282f90cf63b7c38f8ecc8d930d3c10186c9069e137431280a902a2054c022802d073a30e40428c8b1b2a06ea364c34f04091b1690484008c4f09ac148825889bb137431346258c4a1b1426ec2a5073a10cc04d8c8b09b91b1605485490b6b00d437045779efe10747c742c380a60b0a28fcf8d083a3e6a285c70f241d0a0e28587d100bd09de054926d04fd09c62bb827118060a0c5cf427184e209dc5c7409b8866026c14586c482cb05942da843305160a4c1f882a50a3d1b1e3828d228d731ae41468291050630ba35cc6b905160a4c5c246b9935a2f02313c62702e918be5dd8b85080e0c92312c6250c4f0a4c2ac84328c4b15640ba45fb85222bb2161c4610885069678d82c30cb207840fc86250c0214e47988f4b1eb2189c38b8f491eb63d5c30393a7277e29c47598f550bbe06947a9846926510696315803d031617ec0d2865d0f221a9c30e8701038918963008f1b031618bcaa78f311e963d4c01e862b083e17ec7a493a7277e3acc7aa81a50cba1e44353861d038a1b2c172870a8c033d342118f4a858719643188f1b03c207e479892e11e92009430093991d96194c2eb86030c0a3d4c7ab82c325323d52161c18b0c4a120c32e879f0f4a0b0c9ba46a38146028401f898a8d3b17c425e469b8012100234cca67017d190e32187030e610b9e5ee82e7220a13b488c42e789d20b9a34bcbb72a4e04d47ea8efc8d0f16a48b94479aa164d8423c467d9e4602b476346678b2e00d4a1186e08ccb50bc3ad46518b4228ea327c757283516062c885808bd716a42d08af2886f42fc865841f21bd0eb685e8427217509fe21b827f13560eb44e7427f8bd609fc5cb4437978217ac51d40e7886e039a326c64d01cd10b621680e68947128c0734495892a039a245c48b01cd14e629c80e6895f12bc073442b8856039a297c52f01cd14b629680e68a4314840734427884e039a212c42501cd108e21180e688431084073441f883e039a20ec41d01cd10be21780e68b53193c07341558b520552324c05106d10bc68eb82f081ab152406a41db83b615120b5c66902d518e6106936e89bf1a6c26f45f98b22286215ac0a90569167e095859e895b03742564099813237ba2eec3c701910eb613b83ac81a34fec0684483806e120a14ec29d012d16d605487288ab302a41f4450b81520322246c50b0da90d76246809685330a64b16415582aa20b219ac33506560c7c5d1431d863a0d7452f454d81ce156492f95ec885310a40734541823a02540e984a68a7746cc05e45298a9a3d82273c96d0b6a2c3a255c28f051209f45c1449d8a76039a24bccf71c9230ba249d22b21221d3a243c03f191110c63d984e909ce40fa164d0330f6613ac8674253838e060c103c5f91475021e9ef80bd00ee26240438acd01f3125c0734087840e) (q (ReplayFast.packedGroup 6 0x69430486030c0a17bc0f086171e423e347c480251c1e1e643fb868b1f0a134c22783f88d17185c345807f0292154c2e28f908c2f1a2c0fc841f0c2e1b4c79d81490aa61b560fc807f0b8a3d1230bc7910d1601fc0d286090c06175c2f781e10daa0094a5c8e0f034e4e4c30b8fa3055e3b040a489312bc2009c161854f0aa6165c00c85b92a1d1b567948f250daa49a479546d58d6210cc2e28f2e8da707840d2803d083e1a2c35393cf25ea0914207c07f258a3e940a4840f0aa51a2e0d281f90c12180c30281e10da6008c3458f2d1f1a3d0c7dc8e11252a1e4435393cf25ea09149628fbe8da73bbc7738ee51dee00f40128e110f221a9c9e792f5048a4b1477c468b8d16135c03f81a50c12180c7908f890576088c06d81a88d17135c01181a503f218242f781e1089e0fe43f887f90d4e1db40108f19007a4f3c97a8245258a3caa227c07f01b7111405a84b880ff06940fc80310c12181c30181e11e460fc434580310c0e3dcc2279315089e01fc30480310c0e0fc479181a50c0618140f08f971f363bc47848e110576135c06287970efa036a227c6090062181c1f88f23034a180c30285ef03c21aa47b98f9b1f2e3e4c70884d30f321fdc1fc80b5089e10cc0c286b11f324f2431346a99ee63e0c20f8f9280ff07e403f86030c0e182401883f11e4606940f0868b9f2e1aa47c18f390aea4f3c2f8c245258901fe01885f1262a052430480310c0e3c8c0d286030baa1a2c23b82e324961b54369807f00ee021c14646d58292154a369c013004e052403f80eb00ee4bb41a48f970c4e088c4c68179137d1a2e00785d70baa1a2a2f8c1490aa617047cf41a580623d342f886090349017602e90fa8da3171434e46cba73207e493482648be31b0c25e85f11eb506960d28f4e8d933d4c7658f010d8f059c0eb46c38b8a3d6a35ec5072279189e3138f4c889f02d422281f90062182430181e109723c8c22782191d2e52e43c886a70b2e3d3435e92690ae91af62eb85d527d6492c2d68011088613fc2e3468ba7d6492cb2b84fe8aeb3e0c79c93811f31113e304844509723c8c3018f971136111425c82d9089e088c7a6444f888a0faa05ac0b5089e180c30282990aea01d498b4575888a08d2227c0b50692181430182990eb6098e3018fbc816b180c0188263016a02442228f97089e1be403a8eba816b182401882631e4602d416c86070c0618142ba8f970762113c33886751d761af434586c300ea3152361c15722911af6674942f18191a2e15d8ef08aeb098c2ea930a84c70b6422286030baa098c9cc8575096a492c9288013001206fc5b78ed902ce3c3a33dc5c326e515d6222889b0d1602d2131c0b505b211140fc86030c0a15d433a86bd012250bca4991490cf630a41ba83792412153413e826317f91af605a84450aea1a2e33a867105b212d46828c548aeb180c2ba84b48cf702442e293568aeb122c2e28fbc89173e2420f8fa2881f17147e142698426061e3728a90816b0b646e840ad84b20ec2018c6070c0617542448187006236b42518a3b015a112c2ba40ad830e182430386030c0a02b405a840f022208dc134834d19ee3c7c7b882bb08463bb40a48f74881f180c3038187006236b42518a3b015a003c24486090bb219ec0fc82370aca02fc0958dad0946122c21981e11e3e3dc47a48f350446108c01e879d1eea3dec2e085bb2362160c7b884231eea00f4315854f24ce139427d8f05081e15dc3ff87a5007119ee30286030c0e061c05680b50c1208dc134cf1f1e9209a47ae46458c1207f224bc223092d0cae1118c4a84d30f2411182b7092e123c67b40b589120ec2056c5d5030e00c46d684a31476122498540318c0e02b47a48187006202d451d40ad830e00c451d80b5083a061c0188a3b0baa3d2c17180ad1d9500c60c38489088a18242ea81e101520cac9858269083a17bc7a58f210446009470782970f2a09143e692c500623e2a134c6070c12061c30184892c860cac2ea930b0866164c24485d51e923c7c7b88223189611fc1348f7a8657180c30385d50c89061e19581868c8b12242bad30b046d123e16d91b6830f12540c3432b8912181c30185d524124c2c18fc2370d7a1abc7aa42379f1210747bc414f8b2e4fec6ed822b029e487c02d823718ba36946dc8ddd1b8e123c21c94ee846f165c9a593fb29260fd42ba860b0d16179c167414f9ab6053c115c4b31565053e6ed859727f6369411580f7017a053c48b8c5d19da19d446b8ddd23da305c02d80d30f76371a115c1790b2e4fec6ed8c5d16ea0d7428b814f022208ac67688fb2116486c68d8da500b60c7c11b422b9bb6165c9fd8c5d05120cac388822b0fca37743d491ed1846016c322467982f20442322ccad0c8a3692334cf611eba10ac7b246238b2e4ab230dccf70cea330a2b2cf91083a3e02299c42b1f3514b632c84f48a3f10ac7cb45119f5a3e242138fa2860b16b498c83051c7d0c562768315061d13b66918c1f1a1e19cc60c44e99f463de42168fac8943498422344799b5a370433c8c4a888f3e247d1841f1ef110de13d913e87e33c8c0128f728763147c7be40bb817602940e38d47080e45721b8c6c71bb508a66b3822906e230ba1c7cef7025a3c3a1b8c6730ada36b2053c72f014d0cb69d980c0864315bc2b892a50a210a8e2d0852d0e61) (ReplayFast.packedGroup 6 0x4b3404793fd223a01bc06084b314ce1b0c2a6416587560d441158f470d1a0c547a940ff9e8e04e477440fb89ee05940688051030a0a0c22d40d180a246cc07d84f7030a03fc068820a82cb01440ba40d189ee06148d98051010a16d4524848501a2475c26f85b100d615c43b084b70142121c99084910d0d03fe07d80fe826b3d740f28f6526320a1a07dc0fb074e014420488d106b203f60f68f4681f70e9c02888d11a0a09c44db83a711a2014413888f91a0a49ec50140e784fe0a3c51d40db80a20d6205ac60f035d01fe2c9934080ab19640018652809b13642194037806e01348aa841d22d901362158421229500de89f9131084a44d2018c03104f610dc2139130806344e48bf842122a1009625784a31b59006e30d8c06800f1ac47a64003800600c430486070c0618140038f23004a006c9218f4d07623e5c7b082b724d23e643588cf705320b6c8db875a804b00c47cf8007800e000c30486070c06006c9218037030a02440128fbd088e02d43b1855303621a52012c007006e06143018609096a590c00186070c0a00947ae8f7d0122000c30486070c0a01342958055056e088c2588f5b091e1d8a02ac75920fd013621986730dc613c2012c007006e06143018609096a590c22280910036490c00186070c0a17bc0f0804d01b600947a78f250446015403f40db83c218240018037000e10cc36880e680ff48747074037800e000c304860703c200dc2e2807f01b63e04073cf5b0d623dbc7978fc30792088c70792c5295e1e5206dc5c504c502d630186051f7101fe01b85c50c063ef401b85c500060f6430286030c123d6c7e38f6f1e5e0f2415b8496806f180c302803726ae181c00d9243004a000c30483d900fe1114098854d094202d43388d6700660f2488d40b5888a09647248bb505b202d4111856d079241da05ac6e318c901fe00d9243000e000c30486070c0618142f781e124d2036c9f78a3a806f006c92180070006182430386030c0a17bc0f085c300fe02d451d84b9088a00dc12f80db804201347bd8f490d623de205ac6070c12180c25980b7262e02d422a8f751f4651a421a407f8c0e006c92180070006182430181e100fe02d60018607016a3d7420f8f5e816b18143038725004901fe9218f631e9e3e1476a8f751e4a3e8c1e482231c1e1e443ca88630f821a7c14a85f11f4900867a78fa30d623e92003c07f000e3d6c0558ee0800f01fc01080a90972111425e80030c12181c30186050bde001c2e281e1016a3cec07392511e6a3d0c7648eff09a6036a073c04d1e6902d62e281e124861b34026824c80ff008405484bd0972164c22280030c12181c30186050baa17bc0f082e3006e01fc05a80e70b8a00947b1848b1e76097c7928f851e9e3e940c582b70446383c32e81a90f221b7c30e40e780423d1405484bd0c06181c25c8593006e17542eb8041000a02842d781df0392003c7ad81650b92533c0588ec30586112472040b58c0e3e0403f80a9097a181c2e28f7480ff1814303851d0baa0b8c05a800300fe009205ac5d505c602a425c84450006182430386050bde0784026c51d009a009203fc7251eb9013620f84d31e424e747af4025804a3e9a01bc057009e11ea019cf91083e3e02012cf7d083e3e32010c0030c1206f40fe401b80061912003d4e5259a45243ad4005a542493c23d40038006180c00281f91e7d000e0f086050c0618240fc81a50006006c010800524a2113c00385ef1e523c3c7dc8fa3004a4b8c7dd80390f3e1fcc3c986a507f1001e2ec85ef1e523cfc7878fb9004a134c1fc87f10d4e120c0e080391f6e0b949038fba800b008400d8003034a07e430285ef03c202ac07380251c1e1e443cc877f0fee00cc9f59251089e13941fc84d3093a3d0c78980fb048e00140034033803606940f080e71c1e1e44353822300fe00dc01980b50b860084055800f000607e42eb85ef27d64944227804d01fa40b47e59351058618a4283905681fb078479d8ebd00720b0c2838fa881cf00dc05a80210036000c30486051e4a4e6479684d324a23bf497680db82ce2dba05ac03700661a7403f403780064c540d28021015601fc3048603006e3cbc77e85c5096a059c21981852c86024404b8356806f190400184050a3a00c40738805110620048dd9315034a006c03f831303c2383c3c886a7006e171436a8f1700721cc201bc01b034a088c01080ab0c12180c0c28091016a154c1a683f72c860b1a019c01b00fe069430486050bde07847978fc71f56009470784d30f321fdc06d83f88043006c0019399034a07e430486030c0a17542f781e11d923b1c76c8edd004a383c3c887990d4e1fdc925844f00660fe42fe92f509a63b14365840e8037000c9cc81a503f2182430386030bae078478f8f351ef23b3c111803701561e0494c8f7a8007000c30386171ee1000e36986050c06181c30481a500fe185c34585ef03c23c7c7be8f7904461b6c2e28f750dd603f43cf8793004249dc0d18eed00360abc95e80031e0a04d404340fd807a4f3c97a8245258a3dea001c62b007a0d5417281c50f3e1e8c3c98417004249dc776801b00064af4782813501f91bae369807f0db6171430386170c0a3df41a3920d1eea1c5c7bf46db834a180c30386171ef210cc35892691ef51b4e30b86071f011a2e0fc8f348c2f))))) (q (q (q (ReplayFast.packedGroup 6 0x13d41a0834502f6065c00880090086102425281bf078208540aa41bf836216842d483df037d06c605281b109ce143487441b1814a404c0ea81c70a722f9413a9526832f492c383875b153a4524a17874480c7018c2d685491c29018e08780630123071432c40638866168403180910036467c26f869480c7199c5df806282f70c04a9a40d58bf63eaa026c04d28820354026801b021e025c0d881970866030405f804f012e07440d5930b008618c4053869502f50746444802b10a2100490481f6836306c406acbbf009b03542a4804d033f0d140de404d81aa152404b804d03131ce40cb404d83be0354087804d033e06240e8419f809a03542a482a503be043c0cf8189a48609b49778400809b03542a482a503be043c0268189033f391c100830d251e140c1364189a48609b49d48204809b03542a481df03a2490c136860d009a47d42eb85d50d56067c0c2821f031107462a4810f061a140c13693a903a1077e32c810f038b0d1c00181670b46194a06ac10f01aa07140a840378d2a00da0e2c345064252940de41c1884610a47b841bd8eba06c6048806281ab043c92181b1061a0d1406a876083631c1c0878151261603261a083450191059e32c8003241d006e0d8801b293e06c42a4810f05aa1bda00dc01b07d206c200dc1b102ce06f437b8757036215242d680710c2206f437b859502ce1d2c0878d75285e51d48fb8a71275a1a843a493e709ea490c1718265003606fc1ef95271faa07ac4dc41bf89ea490c0f38bf4803713d492184e9121e006c735866d0ab1006e0df8b97003648645fc41bf8956549c5d041bd8362152408782d48363059c0d880910dee4ec43ae41b18362025c8da81968363059c37b93ad23ee1d2421984bd14e21a8426c416782ce045c04884df0ded06ae2b28f9e82cf06ac1a081670ded06ae2a4930e83530ccc13441a3987217720c5c49b10a105f651d8495144d059e2ca942282ab15048e4850700950506891910308424422092d0d10842431a089c20d1bfa0982082c75707d103f661c808481f73c2c0998f62812f0144219809700c500ce0198faa81db1b8c26740db8dc62dba01bc185014613740448ffc806300c42e2803681a30e641a491b703560b6c978865a814306149ef805b143a28bc513858d01421d5c51d8a3d0bf219c4371821c8143061461c80bd143a289c517858d087201444d285971cba27cc07780a109724dc2050c6e102461c341b08e2702a902660bc8a02811f0abc03981850a8a023c04c84df00be137415287df020a05d40be86d9057e2dba04cc18500e60fba047c073030a1f441f7407380e603ea040c431059101ce0408051045601cc3e880c880e7020411591b30b360144039884b27b623440af806d1b120d644d480fc80e7020411585af0b360dd41bc837b259a556c0b8808f113a01ccaea8113116e118c1c3854a811f020434883a300a20d6c040859b0b5e46cc115837b07560dd40b883a325ee031c886808f2ab60de496680a108ce036c02884a5034602640688a3a81b7117c17b89630b064d6493384f481a30a3404c81a906de26fc14789a6811f0e8c04092f706ea16bc0b880c7221a556c1d592cd06f208ac8d9859b00a24a8c0b386f727fa0492040c051010203ec20485af0b2e0bbc256906d02be01bc032824304a1020607d808f017a01441b588fb01c203a404086231cc63aac0df814f008a02fc29780d101da0d6406d40ed8a2e029402281651fe2171417540db8cb24ad2068c08f01020dac07480e11cc606fc31180470a9e1532040c0db011e0dac07488fb07464f6c2cb80bd00a20344076807d2a0602044a4818b2596014c1c084fc81b7023c47d80da81ff0cd418c40ed93524ae46f7408f817a014406880fb0b5e165c25280ff011e06c48f693db17960dd40418e7501da0304244868d02824ff40a783d50a5e06f467b8dad038210e4203882f064a314a0e0c4791b6235bc6e041bd8a2e0a7425582790c5d06c607d80ff00de01940d88051119a0d44047851701a2165c25285af017a0704052859f038a232c66981bd0caa3a343588bf4838b014405e80fb0b3e03fc1a8808f0a2e03442cb84a525da0bc4a30870d1d1a08bc7b641bd80de06f475541c181f603fc0378051119a05061a880bd0b3e05020dec8b712b23d9a0d8c59707020dec605815e82831d6c7b740ff81a203ec03e80ed0b2e02f402880ff0d7226a463e8def107e0f1431c8467035206f40d886e10a5e0504af7835b0a4a17147b141a5846e3e5a0a0c52f0d7206a483680d3034a05043c191bb22020a044e589c51fc626ea0d8c051017a03fc06886b9035203ec4d48c7d27fa0d440d841bd80a2034407f80bd0d7206a41ad8f6e83530f2419789aa834b06940d441b18dee21e47b540ff81a203ec0d881a30b2e540c0ab80bd00a20d6c07f41b181a203ec2cb92cd02be5784a82407d8b2e16bc1b240738b2e16bc03e889d08c22334063811300e60cda0d7c35b0cd1068e0d18f5a834b069416c81ae8353069426181a9035f26bc0c18bb88353163426d8787104d06965de81831361068e8f680510eb5062e7a3813f1e9d059e23b8475087e0c2422089c304d904961a881250a0a46bc1d8831710f1023e07d808f00a223441a880fc82cb0d745fa408f81f60344028808f06a2059418c8f46811f) (ReplayFast.packedGroup 6 0x341407e8355235e0e9c2cb923d006e03242d693070a35055601b8d0501fa197c1d3820d06fa0e147ee80da81930324447414181be160a097d413006d021e0438f0303062cc2043c0370246223c1aa91af0b8a264c824406b806e341407e806b00ba0d548d7808711f21bdc0cc8f6a821f00dc68280fd0a7503fe8d7814081e303fc18e40db806e0e9ca0940c981921c3409180db208e42e4598829301e1036e091849906e20e441499030810f036c0438097806e341407e854e810f00dc06d80971a0a03f4035805d06aa46bc45a80bd074e16b48f188c5021e149432c85c5010e375c99383db0a35043e01b8d0501fa01ac02e8355074e165c10181fd072647dc341816081b700dc04b8d0501fa01ac02e8355235e22d405e88f90b2e056c06d81550752197c0fe810f006e16b468280fd074e4af4b1f82391d4e1b3c8f4410f806e043c075812e82b7223c091870d05cd055632c80db918a13d2064c96f1326411a04bc0371a0a03f4035805d06aa46bc45a88c50192342404b40c9806e231468280fd06aa46bc3188097897219a2043c0370b2e021c2e2815f041e19a2043c03723ee514a035c03700d6384c68280fd255101ae01b83a70b2e01ac0af4081804a032450e407b81f604fcb254075a47600da035c155006e01ac03d923a80d700dc68280fd00ba0d6c01b83a70b2e0584035820d0782341407e826107ca0c1c1c2817e80bb00dc1d3820d28120ef48ff91b32c7a017446480752b9a48249a1939f047901d601b83a7077a58f48d9820d00ba23244b091ff1a0a03f404388f905f63814040887880bb00dc47c91b32812034c1de963d23fe0c4c02e8b81165e2d641948b3680bb00dc02e8d0501fa05dc043405d806e0ef4b1e8d05147a00dc68289eb006e34148d98a1d0b22502406991ff062628ec9ef805b2b8e224c40685f9114a27ba01bc037076a060402e809701b600dc0c2853500ea0ba417085b680eb01d420640ed8c6e0396166924a80eb01740c48037030a0ed4438837f012e0e8403a815b05a2065204bc037076a01745e281b70866058c1398433012e00dc1da85a10eb243ba06dc05d006e0614a3880bd076a036c07283b71ca9036e01b83b5030a51c405e82a50d1a1be437b86952935025e04b863300a9025e3208037030a0ed49cb818d033e065c0db9471073a03b40fd82090df21a3404b81bd1ea5025e01b818528e20ed437c8349068610cc04b873501b616142ad8591243e149c2d585890bea016c1cb83b907e5036e01b818528e20d3c05e8349062605ec29e85e90e6a00dc1da818528e21a3437c834906860c4c06d873f111622443e393650aae13c42f290f31d460e5410d940481b710cc37280db0b162974229417b806e0614a3883b50df21a5406640ed806e0614a3883130c8210cc1da84d1097e05ec3388591038a0d2c05e84cf01da0f820e2c037076a134427195b727d906f62198037076a1134139868e832f067c21981bd07ce06340e78603006e06141d38075038a065a0e7c037030a0e9c03a823f038b4e840ad419f831a067c32c81fb038a53a41cd805c838b063432c81fb033e10cc01b8185076a073c22681c51ace0a2478d81bd21ea1be411380771fb507160e286dc839f058c0cf84330ce63ef40e2c037076a1d620cfc603006e0ed40cf87530d12198ca50805c833f00dc1da95c900b9065e01b83b5030a23a41088194831b01740c4c037076a321a0c3cf4f075a3d2a0bdc037076a1c220bac07724c9036e04b80da811f18047a7405d82ea00dc1da84330ebe017401b83b50ebe023c0bd8187006e061421983b51382058c33990f50d1a0bdcafa94d11a56491c1ba837901ba4c0c1334187886605d40bd8037030a0a244e0816280bb017413e81b682f7025c0ba836902f2150a047c0370a45017e20e8f06806f00dc0c3805f046100de118806102f61bdc04783310462014403080a9006d023e1188051077a023c1f7823100c2137434a893e830f150c0bb817b8c9208c2036c39d00d9023e05491b7011d05568d9818c822f192c0c3405f8fa20a9402f40df8086493a044c1fd040600b461e4085839e02060bb812880c30214054811723da0214683895900a202a41ce83d7077a028c1dd83d92ada01842ce8751182e0b5c3058667010e02049e982cf11121b3c06f92710a0211b42d680890dc202a40518a6302ee0dc41c8850d051640f2040c0850152199c028839d07ae0ef405183bb00c247b447f85cd0b5a2844370812315a21c34926808080c30214683859d073a1d4430580a900a2086403086850cfe4f7ca0480fd017a22c420180b500d60f64b1e956d07761a8c4ac80890c9d020604080ab05f1022605493d3059e4be48fb86cf24e248fc2dc85ad0cfa1b8491a8088813705dc2864089814a298c0bb83910a1a413c8288fed205e596c81e408580a21d5c054808900a202a40518757015201440428089848a09ba042c7570866151402880890e4602941b1808501363fea042c0a9010a150a036d22126b6212c03680c7257a006408685b4821f132471f405d814a0172064c2ab004a28ea031c6b9139a2aac51d401b8036025c031819f03120eec309404d84d6193412c401b8036152408780c902a1006e2a485ad00e2043c0a69261021e0134048854900c635d42d680710b864f9c007801b02a2)) (q (ReplayFast.packedGroup 6 0x46008808b0da2031c04081a302e2180c90792690ef2015432c8633043245d40f0803b0e921d340d88f9d1f323ce41d887191ec207ec7a694b103830fc42ff8f2283632194946888924ae0aca0d1c08b018e020400886d1034602f40bf86e120c609b4301920f24d2015432c86330122161c7ce8f992b363ce438292e68347031c040808b0da2068c93480550cb2566c8ba816304a63e620d1c08b00221b440b8d06304d9031e008808b0da207040df826c8023022c36881a30022104c06391748023003c045810f02e200446b584fe82e3022c0c2810f001e492c2ef8745181243da09dc19f02e2010c53383c5248213fa063c163011608e42a7409b8d661afc861408ba0c6031c0b1917500aa154425c813b018e058c8ba80550d1a4c2c04d808a8277031c0b1917500aa418c27a41198b424602063d063023201540638631037504668318551023212e2098c49d05b2427c124913a823306fc04b906309ea075c171808b0cca02e47f992430d1a07fc60b82d105e5031e0df84b881370b8c921938b0171022e3688659011604ac25c809704c6492c20980f700ad023604d8f5081171b44045808d011602f432c86d10ba22ae409884d50972025c28b93b905824b3c0b286770275023632c84f50972025c1718413249604640cf408b817a196436880f1011a17ac0bb8651012e01ac063825d0826492c2ed85090012135407585a10115023625c86590da203c404b806b018e0b8c12e84132486492c05c85db0a12002404681b70d1a058ca5582a70361075e83185508383126c94641bf812e01520ddc6a903821aa47ba841d1f0906e60eb8179045106d6428802f02a506b60ec86b50d6245520cdc17f03e905d695f86b30d5e45fa07cc49501f228ea0abc0c923d5044e0c4805502ce4c8a081c05502ce1bba02bc00902fe06240868151029a098c16684110026066c921801b02ae06dc106800f0226015c153817504ba131c0ff920902061142089c17f04c60b34004801b03660bcc024405782fe0624009810d029a098c1668157001e08340db800907fa054402181f72486006c0ff8103049e4db402b4103879a0d4a02bd24303fe062402b81be805b05fc1319243005a4d1492581b704c2085c0ff809710be086c0e2819909d208a407184a9054e549c832855d00cf0aa465a402d82fe098c00d92432496175404b8049037206d4014802d01720e0c5b88113118d015e27482010469012602b80490299015e0cd82631fe6050c20d8047069a490c92593d903fe17540c481030a1247dc02b81bb0052066202bc1ad00ce006405c805704ba08b2024c26302a20d3402485d50c7e07fc01681b70375012613180492495066e1968550809305441a7834d0626034c1318011001201240ff819b003e219427484130312036c0db8a8103760c3c11484ed0bae0e3414d8443057a160c3e587c5098220643f2825504e60a241f58c490dd209c2139cdad04b22ed4138c2d90b1a1382137c5d507f509a628886bb04cf1ac47d74263843613d2130c38b23d9097e1e48c3f1fbd068e04b930a806f068c01b407f80fe00da082c105006d03f607e803684bb19ec01b4251860a00da03ec07d006d09369ab8036806300c401b414f829e00da121c667006d08f648a8036824f049c01b423987d200da11bd099006d08c66fc803682db05b401b422b91f600da07bc0f7006d089e1b68036843f0bf401b421da84600da038c071006d086e4818036842b1c9c01b421191f200da107cc7d006d083670a80368417234401b4209a51200da100c8ff006d07f6980803683f31b5c01b41f7991a00da0f6ce19006d07aea04803683cf262c01b41df87ea00da0eed655006d0756b1e803683a7539401b41d1a96e00da0e7cc39006d0736a5280368397524c01b41c9a7b600da0e2d3df006d06f62778036836f341401b419fa5da00da0ccd06d006d065e9688036832b4b3401b418da54600da0c4c5ad006d06162dd8036830316e401b417f8a9200da0bdc5af006d058e3ab803682c312cc01b415f8b9600da0adc5c9006d05562e380368243170c01b410f8b8200da07fc5bf006d03c62de803681b7165c01b40cf8b2a00da064c593006d031ea5684f481373d3c2168f48812f1d14a17917480d719842d9405d9efe3e742158fb280b310947ce40458136081a006c0370b2e0e9c0af8037001a0164035805d1a0a03f447c835b012e011498c80f102b501161d3820d018e0f043cd8045010d025e0068096818f00dc02c8d0501fa01741ad88f9001a0114090806b070a1cdc1c085f3061607748fb81991c09021e5ff8074808b46cc01b8d0501fa036c02e805900d6074c0788351008a0124009800d111e23e405e815b221a021c292400d806e0e9c2cb815f006e341407e8931006e21fc01b805900d6341407e83a7001a004c26480c7019200dc2d6863d0c7e146a064c1dd001e05fa02cc03700d607340e581c90cbe017468280fd074e083447c91af06aa055408780ff0afa15fc1c4825d00b2132406784cb0e26032207fc03711f201740878d0501fa01ac0e48355039a072c32f8161241a058ca63840100aa09b42e280fe82c700dc03583a7039223e402e81cb021e058438685ad1a0a03f42cb8163247a144a0b1c03700d60724386805d021e341407e8355235e143cb254161806e) (q (ReplayFast.packedGroup 6 0x1adc625878108fe4282049c00b1f25019e00580a90c02019c7918f991e72070c7cb407b80163e0a033c4230a323e2c79081c31f110196018800b0182015c01985730222187c21e8529084603ea02bc0c9276500c60058031009606ea019c00b02aa062434c403180161542010c0211e9d00b60198f5a80271b447de400b805a49a40058161012e0154016400b805a004c02b86d102c200c41fd800b00ca111c35880ba80cb1b440b0803107f6061a02bcf5b00163ef4019c6b11f85004e0099399017100b60058065005a019c03d86d100ae00ca03dc16100620fec0468067005a01940b0803107f6002c02b806b84ce13a2033c16104c600b4032800b0da2019c0758fac80cf1b4403290ee805b058404b802d02c200c41fd8011026901960b0803107f6002c0328011012e01ac01681250d6a019a035c161268650bc984406580ca01ac27486d100ae04d2035c00b0d7601ac02b812480d71b4402b82b480cb002c03580650d5a1aec36890c3085a243a035c00b00d61b44274406ba3461ad487a403380ca4662018c00b241200c401980650baa01ac8cc94ad005a04d2035c00b241200c401980650baa01ac35a90f5295a00b4092406b80164824018803300ca17548d194ad005a019e8a2842122bd019622c919b0d6243ba019c5d500a900c690485d5001605843688011005a00cc02a890f00620c8c35886bb035a107c8a04033a4be09a42a6400b801600cc0b0920907f500ce00580330da2015c93481348067002c0329269006501960058057802603b2010cf4b084e3d42005c00b02c2004c93081988017002c010802d0092008427a402d80260392005c1610026177c01680ff0302003c02b83d502fe13e4604800b238d015e01681610da209bc010813480931b4409a403382c2098a016c02d248600840b085d507f613d2016c161004200cc01681110baa36b41fd808d02623742016c161002600b2019c1610042004c019802d8256098c1ea841101ee00b2019c161012e175401081110066012428b83fb037a004c27491ed036101260b080970baa004c02484e9036e47b4033404982c253341ff8865118e07fc16081648067099465b402182c2015400981bd004209bc36880970c6636b40198fc31eb63ef4024825f210a08fc11a4049802605840e38625045100ce36880ff02c2025c2ea85e10925002e0c080ff0016003c9ff402180aa058431885d500420fec0194021837a11f4009c013030207d40c4802127d603c40194021802603c40c080208027004c07f812103ea0124019804b8c620152024c0ff024200860fa80d48027058400982c300d6179c2eb80210da2012420a8493016e067c0b081b71f7a3b843638f168093004c01086d10586177c0fa80550269008616185df03ea008402a84f480430b0c2ef85d702c24994035805303ea02dc30c92430826011c13282330126483c274808d00f6012405e4013a6e6012c05b801300aa18cc316865903c218c42f0864100ca07d402b86d1035e008405d865d021e02ec0c3826502de3b3c79a848110cd05be89790050a7205ba087c1f5017605846d68187016e099416c810f1da205be1258ca2821f099420f8ff11daa120464e40bb9f163dec20f8fa4804307d40c381c11f163dec20f802080af499c0ad404b816e004c02a86330c5a099431885d502ce19649b9804b00ae066c048810f27c63d6c7e181c108160dc405d410f82c2043a02bc01300aa18cc05b863100964dcc0b08057021f1b442ed885e80af015c2a7815a80af004c02a8633016e18c402593730afe543c42f401380ae1b44009811100ca4dcc2bf816f03ba13f40878fbc836305840ec416f80ae004c2a7410f83ea14fc05b819f02c203ac0de81b71a0e06e2075c6bb1f69015e009811100ca4dcc0fa80b709d2023427a805727b24d1c97d819f00f7169435881bd021d015e0fa84f5248605842ed84e90222142426a802701d606dc03d84d52ad20b440ff86970951012640180570059004e032937303ea0584009815b0bb605bc0d884cd03ea13d40b0850900360544024880306a506c60fa84f502c2176c2bf81b10a1213540a88803079a015c31041b182c2176c266416f8bb2131c2e7401383ea1b4400985e103a204d2009c17f0da207d42668013249a04d67c88fb508423e02032c06502c206dc346406582c2004409a806507b2077c938860b059e06c209ac161037d01960db81610022056c9b9857f03ea02dc346816f182e362c032806f1a620b5c065801924e2182c16784cd24ce08140bf81dd09f6044432a81e9021e2f0c2a0833b026905be0ad819502de169c3a841f582c24eca0ecc1b7037107060b086b10d6a4ecc0d7c161035e1b440088446835f05847de8097260a3ed2087c1c702f2143205ac6fb035d022e06080bf009e0cb41368043011605fc926408b8a9e033c39b80430c3213fa003c31f1f32069418f80068023022c3688011021e4a3405a8097037e106413640b58022022c20a810f0116020494686d104da49a43bc80550cb218cc7cc82190bbe45d40f08f390e920ec47a682490aea1e7c3d087930f82070405a81fb01663d841e4829483af05fc2da410f8022022c368810f1572009c20a826d00ea1de2087c08b021e06c660b91e50d19068e34c826c82e33c24782842b1e19031e7d885331ef9) (ReplayFast.packedGroup 6 0x89c37b825100e221e4071407182fe0002035c0b3009a0d1412d807100d63d5ca7181ea80e301ac059834504b602a41a5834f009a4df40b6817f00e20f3c1e6826b2a4e0bfc06d80fd2a06020c31c959280e302a4121404d809a02cc0b6817f069e0d2c03840e3951e26da026c06b02fe1544005804d01660d1412d808382da538406d839d01fa540c34686c8809b02cc1a2834f02fe13d41a5816d09ca050c287807104b61bdc0958083009a408c7d3833f2189020e87590ed0e2e437a038c6f70aa2002c51d8879136e192c7d8406b81660d14007817f0312032403881cd01c60534086808309ea0234284934504b6160c51d85a108be01aa041c16d01660d2c071817f029a1bdc06481cd031201c41a2845d26e61424041802081c702cc064821d079e07340bf818900e20d141a5816d27ee038c046808384b6020a07bc8791f61038e17a81c88167073c0bf815102a60004007816d03121bdc0e280b301fa038c9318159091a0902076c40b0e0a0dc42b08c7281d7053c37040e586c205dc59b40d98da203641ce83d7077a035206cc00b0da2090c51d811103063592015c0db001600e4015812f23ca0574239819481ab002c51d86d100a23d6c05580a31dc1031620a813a8163089405889cc818713242a740bb8a9e000205cc5910b1a28b205bc17716c102ce11b85b4811f549c7ea8f21084a3c9a03fc4c51e9901ce00591b31cee028c80090fb008a1f6202fc41d1dd900f60998668805f00f4783402b805600bc0cc405780be3c2201ecf0d084a3c22011c08f004601cc0c4811d022a00f406d800f0436015c0cc403da4c217b4017892f113a00f2039c0330b6a153a02bc02b08c610042ec902a807b0a7c03f4023807a00cc0478023053e100490480568047008c0bf8073023d020e43c86511f61008e01e8033011e153c04180b30dc21c344b7802280af02cc31a403d811e4ea402b802b11124ecc9758463080217642ea92670832003c27e846f02f606143878123049a051c0a282df007a26840f2403d84d608bc01e4033811e030401584010bb2499c9d980b7001e11bc0c2803280d301a49d94033911200ca05bc5052c661754032408f882a09b202fc05f1e090126024826c81170444039810680f73e7c7da84251f2101e603d8f4c80cf002c05f403f80160302008c00b02fe019c2cc818b002200fc285805500f6023c2bb83c90e320ec42b2957f030a085424c4067801605fc0d1805d80160172032c00b09361002008c03f0016004432c80910006042c080849f018202fc0148e4e8023002c008805d95660cb2008c03f002205fc00580c1017e09b4919804310b2080c91a863b061a278c40d808b012e12a400a403f82fe002c0a3803f065a017404881a280bb002c01f832d02fe068c02e800b007e0cb40bf85990a1601542bb809700ce04da02ec03f069e0d1402cc00b065a02fc0bf865904da010c91a80970c76019c1b8805c807f0524695402380b23eca008c00b07da004494b8023002205fc032801507da185403d40238022112c00a4011801605fc34c800b01820044222841d07da04ac03c83b1016e3bbc01185fd09ae1fd43be803f028e3c1c06280d9055e0aec1798f20807f3bbc00580bf01821114095814b1ebe00fc15c80c300d102de00583ed00f20ec420e81491ebe0fb4005826d0c06483c38c857680f30fb40058011018201e497985648023004421583ed02fe002c7da85990ac9024e00580db02bd023e7ae841d1ebd01ee7a4841d1e95019e005806709b202fc9e4826d0016019c26c849b0d89019e005926900aa18c40c58006802b005400981a500ce4bfc0cc802b10a1019e00980151f123e5c2128fac807303fc0c09261005e11ac22e840126e6176401c80cb02fe1332009c0150026111c0338511274e3b04005865903f63d4c9008f29044224d44e640679ece019c08880150026111c0da851080cf004c09f8fa2807300bc06591c6802b00541f6804b09d2004c02580150a3e3eb200ec00b0971005600a8f7925c23eb200ac6411ef2380400a80011f4610bc7cb801d1f724e9477b86110192117403392431f763cfc01c84e503124ea42c190930a120bb478740678192117435e40398dc24f642758f0e803b00543908fa2802b01ec282801524c20e3c033401580f64ea479485f70a0a3c3c2818fbb09f20624700864108de3b04921801d1e7e424c01c879f0f26069c15787151f72005409e407ba49a01ec209408382fe0744926807b8baa1a6a033c0bd02fe3cca032c00b0d31016602c8f8e805b49a4016403b8aee3e72019c5d500aa002c01d9209006500f68b08059233900ce005826d065a01e47c880331f3d00ee9d4860904d900ce181842500664664877832b210d00ce212847f233500c61ad90ab06b1000600580bf001600c4060805702aa06240198377031a22240278083015249a402a86590c66078403281fb007652f4122808f0c02019c000803d08463e2c7908f890d6e0a5a01ec00b00f600f479c408f801600c4060805700660ddc32c81e100aa18cc9348fa51f26002c06080310936015c0198377269a01e444480a9011e3e8c35b8f2504460a5c00080b68077002c01880c100ae00cc1bb865903c20154319926909364d3403c815503122224054803b00ce3e94049808f1f4602dc1118f24816f)))) (q (q (ReplayFast.packedGroup 6 0x27ac199803a805300a40048001008204444f98327145e00ee01d8127147900ee00080410222084c51d85a10dc6163c06686732366273201cc4f50da209b200fc01f264d00ce00f92a8806300440fc401f80020414121401980020162003c001000e0ecc501400b825e4f440e44009800200f4005801f0a62006451d803102f607140198039008a26dc325803f02c603c40c2800922c615440ba847101010026000803d003200ec005806d0596095c0049599010205ac8b2403f807a002c00c9055007500e601e800b003e14c41ce801900760eec1eb80010066006451d803101e206148b38081236627348718285136d00ce000800b073a00f400c803b00621b9c1e98207030a3e9200cc03d0312002c00f817b003200bc1dd853100160e741eb80f1030a31d47a740198002002c00f8177007a01040bd85310e0a2dfc59b8061073a0eec46491b5003200e45c0808b165e01941898591022d00c6000800b073a00cc05283bd2412482c01e803b0dce00c4940800d139a000400581d507ae1bd40788185136e000451d8009050a020486940338002002c01e8189003e05ec019802f0e0a0392019c001001602941de839d07ae03c40f593c3003e05dc904920b02f61b9c57b9281273e00240408032807b00040c4800b003e05ec483403b8002002c0c4817b12de00ba01cc3d1001500c68da800a8033002c0bd85790ade46cc1ce88a1236a2c343408af7033a2cba005c001031216d4005817b003100be017801f12f603aa017c70d0082048c78a402d800e044400080988057000451740298002280a011ce5d13d500665a380010222060c4d2400b800219e408881771405001e00089a48007028c000c0030052000401d800b01b6003c06080bf00ee013c03780430032030c7454003800e00bc02a802b012e17840118003182e3a9c167802c800f00bc02a802b012e49a4011805d001600b400380310eb601542f083492ace02b2018c029012500b601d811100ba002c060802d017d00be005805d04d900b62bd81330272015c0c98eef00be3bc2011c6590002002c011805d005200ec0b880bf04da4f24088803d025a00b410a802f1f2a3bd47a88faf27ee1adc0638259236a0b4498c854717e900be000800b004600b40f38029042a01740b8803b022204b401e826d017e4f242f580ef00623d347cc8ef10d6a00ba018c05d001610ac04d8eed005f348c9fb833d04b2031a016c00b00ba000401181710076044401e808904da030405f804f016a0d649fe80a68057002c55940298076062405d40218b423ed200fc0410221006e00d821a8027004c028800f0312036c01080110da21d6c1ee820f04da49a400f817300f1007e1298f99003e3e2a010c5050275004e007818901b6082401080d90056004c06281348027082425c91b300aa0bdc016801280430c6c104401b88d607240cc83a307c500269cb801b022200242d482131f41002600493970092008401c846b25ed00869cb81e10036002404493a90046062401780210052079c01880332ae6146c061803f017e0304034809519a500fe07c803f095e02dc088403f92fe27bc077899a806701fc791403183c24e5c011800900364ea40358021005202240c4833d0602146c061910d03d500a603d83dd0eb500860479036803f10747bd401b8036078400f81cf26f9007e004801103c214b200dc1e10cb20044004801b06ee11ac27a401b8012004427a837708d200ec02081e1004208fc03140158522178a004c04b248657cc00d8091003e012c0418031005200fc004803300124d149269243013e0acc0f38943082a00540464033a486074c06b8515299100c68d981e1012206cc16881eb00370784048801f0096020c921801b001600ec00080330112062427c81572be602d41ac93fd00cd006e025801b248657ca00dc04b0106006c04492fb00e1006e11c818903c2024400f835906b6006c2848157221e472200dc09103c20d6c1ac801f0096020c92180c9006201c400d83c10e5e597c08d8046806307841ad82d105a60d6400f924301924b8c018801b078613fc21f80a90da24a6403940a9814653242d48f771e7a3ec477a82b11ea2091c26b80af13a5019e03380a785c6010c05340918096490c71e4015800215440c492430192079c0e982310a120b8c17b8583002a11840588eb0808f000492180470122141c253831115820b8a048c23301be08ea023c189008e14240a080d68037006c1e0803080e30004038808c811300442a7408383c24c3492193a91c7901c60f0827701cd01ae03581ef1e3607cc7a8406b9e3a3d940f88f4680cb01940bb805116b1019614881e10eb61964ab5403b800200460088145182e01043ad803b02fe01c201dc03b00f606ac0c581d680771054008c041047201ac02586590006059c934809102fe0104005801100ca3d3401d8f9906e21264076828913822f9a035c06b00160162035c06b04da086c559805880d705fc34c8059808208e2026d1790da2469a020c06b009a036c2da81cf03d607141ce93fb01ba002ca38814910be248c02c80bf00820222038c00b0b6901b62ec95a680d7013400085b4809b073c026817f0206044c113800100da12e2026c06b009a002c51d80b306960d3c0b689b70c961bdc07b404d80d602cc1a5834f009a4df41a2816d02fe) (ReplayFast.packedGroup 5 0x52b451785a105b2008c8fb8055003e412a011c001005202840034011800200444f98001005228742c8800703d6028406987dd13d500460008a3b005228742c88007008202f42d081a90045001e0008a0300020f1c0148a1d1476004405e802b006e00c40168e93006a22441b380070f8e28bc4f9895d045627aa01bc0010052004405e8a3b051227340158179006d00c60008030806f00044d2823d13e500ae000802b00631cf401b402b80020f1c018888f147600ac0148011017a287405c802d02f200fc29e83390dc6076a01fcb6f002600ea016c001005a28b201dc75b03d900de0168a2e805700040148a1d147619c4015403180020ebc51d803104fa00d4015c02d005500d60008029002202f419c8a3b0b022872018c0010052004405e80f30e0a0ebc19c8a3b143a00c407a8581000200b40188029002202f407987050a620ebc19c8a3b006a0f2c3f187e70f9e205c3b886571cf20ab473385370e620a849e7864710ed00d60008a3b0052004405e8705075e0ce401a4031800200a400880bd0e0a0ebc19c8a3b006200d61af8034806300043828029002202f429883af067228ec50e80310abe158c2b4856b087613cc4158833102e46ec3eb887b1d26068432b8e670e62190c1508647005a063c2b3402d802200b2018c001147600a400880bd00760a244e680f30e0a14c419c8a1d00621ad435b873110f621f440b8809006d00ee0008a3b051e00a400880bd01e61c1429883af06722874337866b0d761cc443d87cf102e195c73c82ad03220a8431585d3279d00de01b84570aaa568201bc05b00e900d632b87cf10f60a8a018c0010052004405e87050a620ce451d80310b421a4c3604031800205f2008c009078e004410f8029003900b6000802d134a00a40bc80bc805b000401480bd0a7a00b44e68211047a00c41b0870d000200a40408207014a01348c6403180020e9c0e48211002639bc10380a50b4900b601d80010052287451d8675017a0ce48f6820f00b605a44ec402980520f1c0648037005a00d4088875b006100d60008a2f005a28f42c78037006a00040148a3b23664ff44e684bb13e500b60008037145e00d401f8111041e0004014853d005a28ec4ec827d040e0294871403f800200b451d8df50212081c05281030a72046201bc001134a000401480370cf100d6014803f000228c44d2800102f200d4088403f805a00fc00080a5040e28c45178a2713b2148420391532466299c7f8403f801200a41e3802d0192056c107875a805b00b401ec08900270004009403b800228f2016c02900220f1c0164029800200a450191b50012000451780410222)) (q (ReplayFast.packedGroup 4 0x12c77040118026036c1ec8047002224441a486590042035200ec01b00b2017c5b04015803623240758a5b005d004e011802b002600f401d401380c200cc1d280410416083c00a8037003a004c368803f03fa00b401280571f3100fe386804f0046126200ec061008200740cb4037804601048f68033074a082c095806100ba00dc00980cf007e083c0268d550a7a01247fb40418036008c5a34015802a02240f6403380c21cdc067812b23da305c01995e10082032c8f184430051018601183ab0056083c8d9820b014a071c02680610026084c87140618e1a126487c402b968e006e00c802b0221005600981ec8013002400d40018002005202fc00101f1001e0428006804b0094003405d800201f2002c0010009016e313800680b312bc00340578002094a02ac1e3000d013e5318006809b4cb4003404b80020272024d07b000d011e004820c808b1b3400340418002589201fc0012a0500de0008948806b0004a82403180024ae2016c00924dd00ae0bb8006805300242c140238306001a00fc0ab000d0046004815e800f00040148a1d000e00440b18a3d0b2228ec338802313d61b943a38893101a071402d8e6d144d00460008007002228f41cf8b9d001200040038011147a08c44d28029008202f44f980ef1476077c0e58a1d042a) (q (ReplayFast.packedGroup 3 0x4a000c00f0036007c5b7853d0022000c00080450da2009402d40018006004c008800101d203840e2816300620344043804306e6196401c40038036007c0008b6f0a7a004c008812b05ba00740028003008655142f58659007200247ca4005808a1b4402d4001803e004c00881630256000406d839d038a009c1df800f0052014c005803508ca118c37b8931000a001a005c2130015000607585310002002e00d80130736007c008816302561bdc094800b1f4e0034368801700a9000600d8011003e004c0b186f702520e7400a87ab1e5a3d5c57b80010589007e028801280230044009812b00a248bc7ad83bd003e) (ReplayFast.packedGroup 0 0x64088800103d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33070 : (runProg 6 (evenMask 217) (s33070,get4 s33070 0) p33070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h60 h63 h64 h68 h78 h80 h88 h100 h103 h106 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R (R Z7117 u64 64) u88 88),(R u1 Z3 1)⟩,⟨(R Z1039 u68 68),Z4857,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5426,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2532 49),(R (R Z6012 u4 4) u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z296,Z3861,Z7534,Z296⟩,⟨Z1212,Z4968,Z1212,Z1212⟩,⟨Z1996,(R Z5538 u120 120),Z1996,Z1996⟩,⟨Z2777,Z6612,Z2777,Z2777⟩⟩,⟨⟨Z541,(R (R Z4468 u63 63) u127 127),Z7690,Z541⟩,⟨Z1395,(R Z5214 u103 103),Z1395,Z1395⟩,⟨Z2222,Z5658,Z2222,Z2222⟩,⟨(R u60 Z3003 60),(R (R (R Z6767 u4 4) u68 68) u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4744 u106 106),Z7819,(R u16 Z787 16)⟩,⟨(R u93 Z1492 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R Z5774 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,(R (R (R Z6847 u4 4) u64 64) u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R Z7169 u64 64),(R u1 Z43 1)⟩,⟨Z1107,(R Z4878 u103 103),Z1107,Z1107⟩,⟨Z1821,(R (R Z5453 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z6247 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4010 u100 100),Z7598,(R Z349 u103 103)⟩,⟨(R u29 Z1267 29),Z4997,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2042,(R Z5567 u106 106),Z2042,Z2042⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6676,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z560,(R Z4583 u100 100),Z7721,Z560⟩,⟨(R u60 Z1420 60),Z5236,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2244,(R Z5703 u120 120),Z2244,Z2244⟩,⟨(R u60 Z3066 60),(R (R Z6797 u4 4) u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z898,(R Z4780 u120 120),(R Z7842 u64 64),Z898⟩,⟨(R u93 Z1531 93),(R (R Z5339 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z5800 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3501,(R (R Z6863 u4 4) u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7344,(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),Z4922,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6444,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z4195,(R Z7647 u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1330,Z5023,Z1330,Z1330⟩,⟨Z2083,(R Z5598 u100 100),Z2083,Z2083⟩,⟨(R Z2861 u64 64),(R (R Z6726 u4 4) u68 68),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4635 u103 103) u120 120),Z7755,(R Z589 u4 4)⟩,⟨Z1442,Z5263,Z1442,Z1442⟩,⟨Z2260,(R (R Z5724 u63 63) u127 127),Z2260,Z2260⟩,⟨(R Z3180 u64 64),(R (R Z6814 u4 4) u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z957,(R Z4803 u100 100),Z957,Z957⟩,⟨(R u93 Z1590 93),(R Z5369 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,(R (R Z5833 u103 103) u120 120),Z2473,Z2473⟩,⟨Z3547,(R (R Z6879 u4 4) u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z266,Z3817,(R Z7396 u64 64),Z266⟩,⟨(R Z1195 u88 88),Z4943,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,Z5501,Z1954,Z1954⟩,⟨(R u113 Z2713 113),(R Z6532 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z491 78),Z4336,(R Z7668 u88 88),(R u78 Z491 78)⟩,⟨Z1358,(R (R Z5050 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2161,(R (R Z5624 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u60 Z2950 60),(R (R (R Z6747 u4 4) u64 64) u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4707 u63 63) u127 127),Z7794,(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5288 u103 103) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),(R (R Z5746 u63 63) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z6831 u4 4) u68 68),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z989,(R Z4830 u103 103),Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5399 u106 106) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,Z7004,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7138,(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R (R Z4861 u100 100) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1772,(R Z5433 u100 100),Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R (R (R Z6028 u4 4) u64 64) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z310,Z3868,Z7558,Z310⟩,⟨Z1216,Z4979,Z1216,Z1216⟩,⟨Z2030,(R Z5546 u100 100),Z2030,Z2030⟩,⟨(R Z2782 u120 120),Z6624,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z545,(R (R Z4511 u63 63) u127 127),(R Z7704 u64 64),Z545⟩,⟨Z1408,(R Z5218 u120 120),Z1408,Z1408⟩,⟨Z2230,(R Z5670 u100 100),Z2230,Z2230⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6771 u4 4) u68 68),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4750 u63 63) u127 127),Z7823,(R u16 Z797 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5318,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2331 45),(R (R Z5779 u100 100) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,(R (R Z6851 u4 4) u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7314,(R u65 Z67 65)⟩,⟨Z1116,(R Z4884 u106 106),Z1116,Z1116⟩,⟨Z1829,(R Z5457 u106 106),Z1829,Z1829⟩,⟨(R u49 Z2590 49),Z6352,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,(R Z4019 u103 103),Z7630,Z353⟩,⟨(R u93 Z1292 93),Z5003,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,(R Z5573 u120 120),Z2046,Z2046⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6696,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z564,(R Z4591 u103 103),(R Z7731 u64 64),Z564⟩,⟨Z1424,Z5242,Z1424,Z1424⟩,⟨(R u60 Z2248 60),(R (R Z5710 u100 100) u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6801 u4 4) u68 68),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z908,Z4785,(R Z7852 u64 64),Z908⟩,⟨(R u93 Z1535 93),Z5347,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z5809,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R (R Z6867 u4 4) u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R Z7352 u64 64),(R u65 Z130 65)⟩,⟨Z1155,(R Z4927 u100 100),Z1155,Z1155⟩,⟨Z1930,(R (R Z5480 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u60 Z2645 60),(R Z6476 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4223 u103 103),(R Z7653 u88 88),(R u65 Z440 65)⟩,⟨Z1336,(R Z5030 u103 103),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5603,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2866 u64 64),(R (R Z6735 u4 4) u68 68),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z607,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7770,Z607⟩,⟨Z1450,(R Z5272 u100 100),Z1450,Z1450⟩,⟨Z2275,(R Z5730 u103 103),Z2275,Z2275⟩,⟨Z3195,(R (R (R Z6819 u4 4) u68 68) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z967,(R Z4809 u120 120),Z967,Z967⟩,⟨(R u16 Z1623 16),(R Z5377 u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2484 u80 80),(R (R Z5843 u106 106) u120 120),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3568,(R (R (R Z6883 u4 4) u64 64) u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z277,Z3826,(R Z7503 u88 88),Z277⟩,⟨(R Z1199 u88 88),(R Z4948 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,(R (R Z5508 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2734,Z6544,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z502 78),(R Z4356 u120 120),(R Z7674 u88 88),(R u78 Z502 78)⟩,⟨Z1369,Z5193,Z1369,Z1369⟩,⟨Z2198,(R Z5636 u106 106),Z2198,Z2198⟩,⟨(R u60 Z2962 60),(R (R (R Z6752 u4 4) u68 68) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z750,(R (R Z4731 u63 63) u127 127),Z7801,Z750⟩,⟨(R u29 Z1474 29),(R Z5293 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2309 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,(R (R Z6835 u4 4) u68 68),Z3325,Z3325⟩⟩,⟨⟨Z994,Z4836,Z994,Z994⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5404 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z5960 u4 4) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,Z7060,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,Z7150,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4866 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,(R Z5439 u120 120),Z1811,Z1811⟩,⟨(R u113 Z2556 113),(R Z6124 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z329,Z3876,(R Z7567 u88 88),Z329⟩,⟨Z1220,(R Z4984 u106 106),Z1220,Z1220⟩,⟨Z2034,Z5553,Z2034,Z2034⟩,⟨(R Z2786 u120 120),Z6644,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z550,(R Z4527 u106 106),Z7710,Z550⟩,⟨Z1412,Z5226,Z1412,Z1412⟩,⟨Z2236,(R (R Z5679 u63 63) u127 127),Z2236,Z2236⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6775 u4 4) u68 68),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4771,(R Z7831 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),Z5325,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,(R (R (R Z6855 u4 4) u64 64) u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7332 u88 88),(R u65 Z71 65)⟩,⟨Z1120,(R (R Z4893 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1839,Z5462,Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z6396,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4043,(R Z7637 u88 88),(R u16 Z367 16)⟩,⟨Z1309,(R Z5008 u120 120),Z1309,Z1309⟩,⟨Z2050,Z5579,Z2050,Z2050⟩,⟨Z2844,(R (R Z6718 u4 4) u68 68),Z2844,Z2844⟩⟩,⟨⟨Z569,Z4603,Z7736,Z569⟩,⟨(R u60 Z1428 60),Z5247,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2252 60),(R Z5715 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z6806 u4 4) u68 68) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z926,(R Z4792 u106 106),Z926,Z926⟩,⟨(R u29 Z1555 29),(R Z5353 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5819 u103 103) u106 106) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3534,(R (R Z6871 u4 4) u68 68),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3765,Z7366,(R u65 Z226 65)⟩,⟨Z1170,Z4931,Z1170,Z1170⟩,⟨Z1945,(R Z5489 u106 106),Z1945,Z1945⟩,⟨Z2651,(R (R Z6491 u64 64) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R Z455 u77 77),Z4247,(R (R Z7659 u64 64) u88 88),(R Z455 u77 77)⟩,⟨Z1347,(R Z5037 u106 106),Z1347,Z1347⟩,⟨Z2144,(R (R Z5610 u100 100) u106 106),Z2144,Z2144⟩,⟨(R u113 Z2927 113),(R (R Z6739 u4 4) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4668 u106 106),Z7777,(R (R Z616 u68 68) u80 80)⟩,⟨Z1460,Z5279,Z1460,Z1460⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5734 u106 106) u120 120),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3207,(R (R (R Z6823 u4 4) u68 68) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z972,(R Z4816 u100 100),Z972,Z972⟩,⟨(R (R Z1653 u80 80) u88 88),Z5385,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3574,Z6952,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z285,Z3830,(R Z7508 u88 88),Z285⟩,⟨Z1204,(R Z4956 u100 100),Z1204,Z1204⟩,⟨Z1969,Z5527,Z1969,Z1969⟩,⟨Z2748,Z6564,Z2748,Z2748⟩⟩,⟨⟨Z519,Z4427,(R Z7678 u88 88),Z519⟩,⟨Z1384,Z5203,Z1384,Z1384⟩,⟨Z2211,Z5645,Z2211,Z2211⟩,⟨Z2990,(R (R Z6756 u4 4) u68 68),Z2990,Z2990⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4736,Z7806,(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1481 29),Z5298,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R (R Z6839 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z1002,Z4844,Z1002,Z1002⟩,⟨Z1729,(R (R Z5411 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u49 Z2523 49),(R (R Z5980 u4 4) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3632,Z7100,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3686,Z7159,(R u65 Z34 65)⟩,⟨Z1095,(R Z4872 u120 120),Z1095,Z1095⟩,⟨(R Z1815 u100 100),Z5445,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2575,Z6208,Z2575,Z2575⟩⟩,⟨⟨Z340,Z3881,(R Z7576 u88 88),Z340⟩,⟨Z1254,(R (R Z4990 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2038,(R Z5560 u103 103),Z2038,Z2038⟩,⟨Z2797,Z6664,Z2797,Z2797⟩⟩,⟨⟨Z556,(R (R Z4552 u63 63) u127 127),Z7716,Z556⟩,⟨Z1416,Z5230,Z1416,Z1416⟩,⟨Z2240,Z5693,Z2240,Z2240⟩,⟨(R u60 Z3056 60),(R (R Z6793 u4 4) u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4775,(R Z7836 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5330 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R (R Z5792 u103 103) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,(R (R Z6859 u4 4) u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R Z7337 u88 88),(R u1 Z102 1)⟩,⟨Z1140,(R Z4899 u120 120),Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R (R Z5466 u100 100) u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4084 u100 100),(R Z7641 u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1323,(R (R Z5017 u100 100) u120 120),Z1323,Z1323⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R Z5586 u63 63) u127 127),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2852,(R (R Z6722 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4619 u63 63) u127 127),Z7749,(R u16 Z577 16)⟩,⟨(R u60 Z1432 60),(R Z5258 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2256 60),Z5719,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6810 u4 4) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z933,Z4799,Z933,Z933⟩,⟨(R u29 Z1567 29),Z5364,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2466,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2466,Z2466⟩,⟨Z3542,(R (R Z6875 u4 4) u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3793,Z7383,(R Z244 u77 77)⟩,⟨Z1186,(R (R Z4936 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1949,Z5494,Z1949,Z1949⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6508,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z483,Z4319,(R Z7663 u88 88),Z483⟩,⟨Z1354,(R Z5043 u120 120),Z1354,Z1354⟩,⟨Z2157,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2157,Z2157⟩,⟨(R u113 Z2939 113),(R (R Z6743 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4692 u63 63) u127 127),Z7785,(R u78 Z715 78)⟩,⟨(R Z1464 u124 124),(R (R Z5284 u63 63) u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2299 45),Z5741,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z6827 u4 4) u68 68) u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z984,(R (R Z4825 u63 63) u127 127),Z984,Z984⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5393 u103 103) u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z5858 u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R Z6979 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z289,Z3854,Z7516,Z289⟩,⟨Z1208,Z4961,Z1208,Z1208⟩,⟨Z1974,(R Z5534 u103 103),Z1974,Z1974⟩,⟨Z2754,Z6603,Z2754,Z2754⟩⟩,⟨⟨Z531,Z4451,(R Z7683 u88 88),Z531⟩,⟨Z1390,Z5208,Z1390,Z1390⟩,⟨Z2217,(R (R Z5652 u63 63) u127 127),Z2217,Z2217⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6760 u4 4) u68 68),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4740,Z7813,(R u16 Z783 16)⟩,⟨(R u93 Z1486 93),Z5305,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R (R Z5769 u100 100) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R (R Z6843 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z1024,(R Z4851 u103 103),Z1024,Z1024⟩,⟨Z1737,Z5420,Z1737,Z1737⟩,⟨(R u49 Z2528 49),(R (R Z5996 u4 4) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,(R Z7113 u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,Z7125,(R u1 Z5 1)⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R Z4858 u63 63) u127 127),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z1763 u106 106),(R Z5427 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2549 113),(R (R Z6016 u4 4) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3862,Z7547,Z300⟩,⟨Z1213,Z4970,Z1213,Z1213⟩,⟨Z1999,Z5540,Z1999,Z1999⟩,⟨Z2778,Z6613,Z2778,Z2778⟩⟩,⟨⟨Z542,Z4479,(R Z7696 u64 64),Z542⟩,⟨Z1396,(R Z5215 u106 106),Z1396,Z1396⟩,⟨Z2223,(R (R Z5662 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u60 Z3007 60),(R (R Z6768 u4 4) u68 68),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z794 16),Z4746,Z7820,(R u16 Z794 16)⟩,⟨(R u93 Z1493 93),Z5313,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5775 u100 100) u120 120),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3433,(R (R Z6848 u4 4) u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R Z7235 u88 88),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z4879 u103 103) u120 120),Z1108,Z1108⟩,⟨Z1823,(R Z5454 u100 100),Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6255,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4011 u100 100),Z7614,(R Z350 u103 103)⟩,⟨(R u93 Z1281 93),(R Z4998 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,(R (R Z5568 u106 106) u120 120),Z2043,Z2043⟩,⟨(R (R Z2835 u120 120) u127 127),Z6677,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z561,(R (R (R Z4586 u63 63) u100 100) u127 127),(R Z7722 u64 64),Z561⟩,⟨Z1421,Z5238,Z1421,Z1421⟩,⟨(R u60 Z2245 60),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),(R (R Z6798 u4 4) u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z905,Z4782,(R Z7845 u64 64),Z905⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5340,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2384 45),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3503,(R (R Z6864 u4 4) u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7346,(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z4923,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5474 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2633 60),(R Z6460 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z406,Z4203,(R Z7648 u88 88),Z406⟩,⟨Z1332,(R Z5025 u120 120),Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z5599,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2862 u64 64),(R (R (R Z6730 u4 4) u64 64) u68 68),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z594,(R (R Z4636 u103 103) u120 120),Z7764,Z594⟩,⟨Z1444,(R Z5264 u120 120),Z1444,Z1444⟩,⟨(R u60 Z2261 60),(R (R Z5725 u103 103) u106 106),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3181 u64 64),(R (R Z6815 u4 4) u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z959,Z4804,Z959,Z959⟩,⟨(R u93 Z1591 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2475,Z2475⟩,⟨Z3563,(R (R (R Z6880 u4 4) u64 64) u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z270,Z3818,Z7490,Z270⟩,⟨(R Z1196 u88 88),(R Z4945 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,(R (R Z5502 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z6535,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4343 u106 106),(R Z7669 u88 88),(R u78 Z496 78)⟩,⟨Z1359,(R Z5052 u120 120),Z1359,Z1359⟩,⟨Z2162,(R Z5627 u103 103),Z2162,Z2162⟩,⟨(R u60 Z2958 60),(R (R Z6748 u4 4) u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4708 u63 63) u127 127),Z7797,(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1471 29),(R Z5290 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),(R Z5748 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z6832 u4 4) u68 68),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z990,(R Z4831 u106 106),Z990,Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5401 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,Z7017,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,Z7143,(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),(R Z4862 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1788,Z5434,Z1788,Z1788⟩,⟨(R u113 Z2553 113),(R Z6056 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,Z3873,(R Z7560 u64 64),Z320⟩,⟨Z1217,Z4980,Z1217,Z1217⟩,⟨Z2031,(R (R Z5547 u100 100) u120 120),Z2031,Z2031⟩,⟨(R Z2783 u120 120),(R Z6625 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z546,(R (R Z4512 u63 63) u127 127),Z7705,Z546⟩,⟨Z1409,Z5220,Z1409,Z1409⟩,⟨Z2231,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2231,Z2231⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6772 u4 4) u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4768,Z7824,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5321,Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R Z5781 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,(R (R Z6852 u4 4) u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R Z7320 u88 88),(R u65 Z68 65)⟩,⟨Z1117,(R (R Z4885 u106 106) u120 120),Z1117,Z1117⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4023 u106 106),(R Z7631 u64 64),(R u16 Z361 16)⟩,⟨(R u93 Z1293 93),(R Z5004 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,Z5575,Z2047,Z2047⟩,⟨(R (R Z2839 u103 103) u127 127),Z6704,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z565,(R Z4592 u103 103),(R Z7732 u64 64),Z565⟩,⟨Z1425,(R Z5243 u120 120),Z1425,Z1425⟩,⟨Z2249,(R Z5711 u100 100),Z2249,Z2249⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6802 u4 4) u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z920,Z4788,Z920,Z920⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5350,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2397 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3530,(R (R (R Z6868 u4 4) u64 64) u68 68),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3762,Z7356,(R Z139 u68 68)⟩,⟨Z1158,Z4928,Z1158,Z1158⟩,⟨Z1936,(R (R Z5484 u103 103) u120 120),Z1936,Z1936⟩,⟨(R u60 Z2646 60),(R Z6480 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4227 u106 106),(R Z7654 u88 88),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5032 u103 103) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2128 109),(R Z5604 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R (R (R Z6736 u4 4) u68 68) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4655 u106 106),Z7771,(R (R Z612 u68 68) u80 80)⟩,⟨Z1451,(R (R Z5273 u100 100) u120 120),Z1451,Z1451⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z5731 u63 63) u103 103) u127 127),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3197,(R (R (R Z6820 u4 4) u68 68) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z968,Z4811,Z968,Z968⟩,⟨(R Z1628 u64 64),(R (R Z5378 u100 100) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2485 u80 80),(R Z5845 u106 106),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3569,Z6925,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u78 Z281 78),Z3827,(R Z7505 u88 88),(R u78 Z281 78)⟩,⟨Z1200,Z4950,Z1200,Z1200⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨Z2737,Z6548,Z2737,Z2737⟩⟩,⟨⟨(R Z509 u106 106),Z4363,(R Z7675 u88 88),(R Z509 u106 106)⟩,⟨Z1370,Z5194,Z1370,Z1370⟩,⟨Z2199,(R (R (R Z5637 u63 63) u106 106) u127 127),Z2199,Z2199⟩,⟨Z2965,(R (R Z6753 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z768,(R (R Z4732 u63 63) u127 127),(R Z7802 u64 64),Z768⟩,⟨(R u29 Z1477 29),(R (R Z5294 u106 106) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2310 45),(R Z5756 u100 100),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3327,(R (R Z6836 u4 4) u68 68),Z3327,Z3327⟩⟩,⟨⟨Z996,(R (R Z4837 u63 63) u127 127),Z996,Z996⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5407 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5964 u4 4) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,Z7061,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7152,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5441,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2557 113),Z6131,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3877,(R Z7571 u88 88),Z331⟩,⟨Z1221,Z4986,Z1221,Z1221⟩,⟨Z2035,Z5554,Z2035,Z2035⟩,⟨Z2787,Z6648,Z2787,Z2787⟩⟩,⟨⟨Z551,Z4535,Z7712,Z551⟩,⟨Z1413,(R Z5227 u103 103),Z1413,Z1413⟩,⟨Z2237,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2237,Z2237⟩,⟨(R Z3051 u127 127),(R (R Z6776 u4 4) u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4772,(R Z7832 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5326 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,(R (R Z6856 u4 4) u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z7334 u88 88),Z88⟩,⟨Z1121,(R Z4894 u120 120),Z1121,Z1121⟩,⟨(R Z1840 u4 4),(R (R Z5463 u63 63) u127 127),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2605 113),Z6416,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4045 u63 63) u127 127),(R Z7638 u88 88),(R u16 Z368 16)⟩,⟨Z1316,Z5010,Z1316,Z1316⟩,⟨Z2071,(R (R Z5580 u63 63) u127 127),Z2071,Z2071⟩,⟨Z2846,(R (R (R Z6719 u4 4) u68 68) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z571 16),(R Z4607 u120 120),Z7739,(R u16 Z571 16)⟩,⟨(R u60 Z1429 60),Z5253,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2253,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2253,Z2253⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6807 u4 4) u68 68),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z930,Z4794,Z930,Z930⟩,⟨(R u29 Z1556 29),Z5358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),Z2435,Z2435⟩,⟨Z3536,(R (R Z6872 u4 4) u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3767,Z7372,(R u65 Z227 65)⟩,⟨Z1171,Z4932,Z1171,Z1171⟩,⟨Z1946,(R (R Z5490 u106 106) u120 120),Z1946,Z1946⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z6492 u64 64) u88 88),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z459,(R (R Z4251 u63 63) u127 127),(R Z7660 u88 88),Z459⟩,⟨Z1348,(R (R Z5038 u106 106) u120 120),Z1348,Z1348⟩,⟨Z2150,(R Z5612 u100 100),Z2150,Z2150⟩,⟨(R u113 Z2928 113),(R (R Z6740 u4 4) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R (R Z4671 u63 63) u106 106) u127 127),Z7778,(R (R Z617 u68 68) u80 80)⟩,⟨(R Z1461 u124 124),Z5280,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R Z5736 u106 106),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3208,(R (R (R Z6824 u4 4) u68 68) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z979,(R Z4819 u106 106),Z979,Z979⟩,⟨(R Z1654 u88 88),(R Z5386 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,(R Z6971 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z286,Z3831,(R Z7509 u88 88),Z286⟩,⟨Z1205,Z4957,Z1205,Z1205⟩,⟨Z1971,(R (R Z5531 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2749,Z6572,Z2749,Z2749⟩⟩,⟨⟨Z522,Z4435,(R Z7679 u88 88),Z522⟩,⟨Z1385,(R Z5204 u120 120),Z1385,Z1385⟩,⟨Z2212,(R (R Z5646 u63 63) u127 127),Z2212,Z2212⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6757 u4 4) u68 68),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4737,(R Z7807 u64 64),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1483 29),Z5301,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R (R Z6840 u4 4) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z1004,(R (R Z4848 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1730,(R Z5413 u120 120),Z1730,Z1730⟩,⟨(R u49 Z2524 49),(R (R (R Z5984 u4 4) u68 68) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,(R Z7106 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3688,Z7163,Z35⟩,⟨Z1096,Z4874,Z1096,Z1096⟩,⟨(R Z1817 u103 103),Z5449,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z6212,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3991,(R (R Z7577 u64 64) u88 88),Z343⟩,⟨(R u29 Z1255 29),Z4991,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2039,(R Z5561 u103 103),Z2039,Z2039⟩,⟨Z2803,Z6668,Z2803,Z2803⟩⟩,⟨⟨Z557,(R Z4555 u100 100),(R Z7717 u64 64),Z557⟩,⟨(R u60 Z1417 60),(R Z5231 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2241,(R (R Z5697 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u60 Z3060 60),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z883,(R Z4776 u103 103),(R Z7839 u64 64),Z883⟩,⟨(R u93 Z1528 93),Z5334,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3496,(R (R Z6860 u4 4) u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R Z7338 u88 88),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4900 u63 63) u120 120) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5467 u100 100),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2615 113),Z6432,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z4095 u106 106),(R Z7643 u88 88),(R (R Z401 u68 68) u80 80)⟩,⟨Z1327,(R Z5019 u100 100),Z1327,Z1327⟩,⟨(R (R Z2080 u103 103) u120 120),Z5587,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2853,(R (R Z6723 u4 4) u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4620 u63 63) u127 127),Z7750,(R u16 Z578 16)⟩,⟨(R u60 Z1433 60),Z5259,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2257,Z5720,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6811 u4 4) u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z934,Z4800,Z934,Z934⟩,⟨(R u93 Z1580 93),(R Z5365 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2467,(R (R Z5828 u103 103) u120 120),Z2467,Z2467⟩,⟨Z3543,(R (R Z6876 u4 4) u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z247,Z3794,Z7384,Z247⟩,⟨Z1190,Z4939,Z1190,Z1190⟩,⟨Z1950,(R Z5495 u120 120),Z1950,Z1950⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6512,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z484 u14 14),Z4323,(R Z7664 u88 88),(R Z484 u14 14)⟩,⟨Z1355,Z5045,Z1355,Z1355⟩,⟨Z2158,Z5620,Z2158,Z2158⟩,⟨Z2946,(R (R Z6744 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4693 u120 120),Z7787,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5285 u103 103) u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R (R Z6828 u4 4) u64 64) u68 68) u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z985,Z4827,Z985,Z985⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5396 u63 63) u103 103) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,(R (R Z6981 u64 64) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3858,Z7517,(R u78 Z290 78)⟩,⟨Z1209,(R Z4962 u120 120),Z1209,Z1209⟩,⟨Z1975,(R Z5535 u106 106),Z1975,Z1975⟩,⟨Z2757,Z6604,Z2757,Z2757⟩⟩,⟨⟨Z534,Z4463,(R (R Z7684 u64 64) u88 88),Z534⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨Z2218,(R Z5653 u100 100),Z2218,Z2218⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R (R Z6763 u4 4) u64 64) u68 68),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4741 u100 100),(R Z7814 u64 64),(R u16 Z784 16)⟩,⟨(R u93 Z1488 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z5770 u100 100) u106 106) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,(R (R Z6844 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z1030,(R Z4852 u106 106),Z1030,Z1030⟩,⟨(R (R Z1759 u100 100) u106 106),Z5422,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2529 49),(R (R Z6000 u4 4) u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,(R Z7114 u88 88),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,Z7128,(R u1 Z12 1)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4859 u100 100),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1765,(R (R Z5430 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R Z6020 u4 4) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3864,Z7552,Z308⟩,⟨Z1214,(R Z4975 u120 120),Z1214,Z1214⟩,⟨Z2001,(R (R Z5541 u63 63) u127 127),Z2001,Z2001⟩,⟨Z2780,Z6615,Z2780,Z2780⟩⟩,⟨⟨Z543,(R Z4487 u106 106),Z7698,Z543⟩,⟨Z1406,Z5216,Z1406,Z1406⟩,⟨Z2224,(R Z5667 u100 100),Z2224,Z2224⟩,⟨(R u60 Z3009 60),(R (R Z6769 u4 4) u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4747 u120 120),Z7821,(R u16 Z795 16)⟩,⟨(R u93 Z1495 93),Z5316,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,(R Z5777 u100 100),Z2329,Z2329⟩,⟨Z3434,(R (R Z6849 u4 4) u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7307,(R u1 Z45 1)⟩,⟨Z1111,(R Z4881 u103 103),Z1111,Z1111⟩,⟨Z1824,Z5455,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6280,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4012 u100 100),Z7628,(R Z351 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z5001 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R (R (R Z5571 u63 63) u106 106) u127 127),Z2044,Z2044⟩,⟨(R (R Z2836 u103 103) u120 120),Z6680,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z562,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7724,Z562⟩,⟨(R u60 Z1422 60),(R Z5239 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2246,(R (R Z5707 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u60 Z3068 60),(R (R Z6799 u4 4) u68 68),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z906,(R (R Z4783 u63 63) u127 127),(R Z7847 u64 64),Z906⟩,⟨(R u93 Z1533 93),Z5341,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,(R (R Z6865 u4 4) u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7348,(R u65 Z128 65)⟩,⟨Z1148,Z4924,Z1148,Z1148⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨(R u60 Z2637 60),(R Z6468 u88 88),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4211,(R Z7649 u88 88),(R u1 Z408 1)⟩,⟨Z1333,Z5027,Z1333,Z1333⟩,⟨(R u45 Z2089 45),(R Z5600 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2864 u64 64),(R (R Z6731 u4 4) u68 68),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z595,(R Z4643 u103 103),(R Z7765 u64 64),Z595⟩,⟨Z1445,Z5266,Z1445,Z1445⟩,⟨(R u60 Z2262 60),(R Z5726 u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3182 u64 64),(R (R (R Z6817 u4 4) u64 64) u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z960,(R Z4806 u106 106),Z960,Z960⟩,⟨(R u93 Z1593 93),(R Z5373 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2478,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2478,Z2478⟩,⟨Z3564,(R (R Z6881 u4 4) u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u78 Z275 78),Z3823,Z7495,(R u78 Z275 78)⟩,⟨(R Z1197 u88 88),Z4946,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,(R Z5504 u120 120),Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6536,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z497 78),Z4351,(R Z7671 u88 88),(R u78 Z497 78)⟩,⟨Z1360,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1360,Z1360⟩,⟨Z2189,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2189,Z2189⟩,⟨(R u60 Z2959 60),(R (R Z6750 u4 4) u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z724,(R Z4715 u120 120),Z7798,Z724⟩,⟨(R u29 Z1472 29),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2307 45),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3317,(R (R Z6833 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z991,Z4833,Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5402 u63 63) u106 106) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R Z7035 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7148,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R Z4863 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,(R Z5436 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6088,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z321,Z3874,Z7562,Z321⟩,⟨Z1218,Z4982,Z1218,Z1218⟩,⟨Z2032,(R Z5549 u100 100),Z2032,Z2032⟩,⟨(R Z2784 u120 120),Z6632,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z547,(R Z4516 u100 100),Z7706,Z547⟩,⟨Z1410,(R (R Z5221 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2232,Z5675,Z2232,Z2232⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6773 u4 4) u68 68),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4769,Z7828,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5322,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,(R (R Z6853 u4 4) u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7325,(R u65 Z69 65)⟩,⟨Z1118,(R Z4887 u106 106),Z1118,Z1118⟩,⟨Z1832,Z5459,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6380,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4031,(R Z7635 u88 88),(R u16 Z362 16)⟩,⟨Z1304,Z5006,Z1304,Z1304⟩,⟨Z2048,(R (R Z5576 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2841,(R Z6708 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z566 16),(R Z4595 u106 106),Z7733,(R u16 Z566 16)⟩,⟨(R u60 Z1426 60),Z5245,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2250 60),(R Z5712 u100 100),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6803 u4 4) u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z921,(R Z4789 u100 100),Z921,Z921⟩,⟨Z1553,(R (R Z5351 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3531,(R (R Z6869 u4 4) u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3763,Z7357,(R u1 Z195 1)⟩,⟨Z1167,(R Z4929 u103 103),Z1167,Z1167⟩,⟨Z1937,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1937,Z1937⟩,⟨Z2647,(R Z6488 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z4235,(R Z7655 u88 88),(R u65 Z446 65)⟩,⟨Z1344,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1344,Z1344⟩,⟨(R Z2133 u106 106),Z5606,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2895 49),(R (R Z6737 u4 4) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z4659 u106 106) u120 120),Z7772,(R (R Z613 u68 68) u80 80)⟩,⟨Z1453,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1453,Z1453⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5732 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3199,(R (R (R Z6821 u4 4) u68 68) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z969,(R (R Z4812 u63 63) u127 127),Z969,Z969⟩,⟨Z1639,(R Z5380 u100 100),Z1639,Z1639⟩,⟨(R Z2486 u80 80),(R (R (R Z5846 u63 63) u106 106) u127 127),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3570,Z6948,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u78 Z282 78),Z3828,(R Z7506 u88 88),(R u78 Z282 78)⟩,⟨Z1202,(R (R Z4951 u63 63) u127 127),Z1202,Z1202⟩,⟨Z1966,(R (R Z5520 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2744,Z6552,Z2744,Z2744⟩⟩,⟨⟨Z512,(R (R Z4367 u63 63) u127 127),(R Z7676 u88 88),Z512⟩,⟨Z1380,Z5197,Z1380,Z1380⟩,⟨Z2209,(R (R Z5642 u63 63) u127 127),Z2209,Z2209⟩,⟨Z2971,(R (R Z6754 u4 4) u68 68),Z2971,Z2971⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4734,Z7803,(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1479 29),(R Z5296 u106 106),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2312 45),(R (R Z5757 u100 100) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,(R (R Z6837 u4 4) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z998,(R Z4839 u100 100),Z998,Z998⟩,⟨Z1712,(R Z5408 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z5968 u4 4) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3619,Z7064,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z7154,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R Z4869 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5442 u63 63) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2558 113),Z6148,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z3878,(R Z7572 u88 88),Z332⟩,⟨Z1222,(R Z4987 u120 120),Z1222,Z1222⟩,⟨Z2036,(R Z5555 u120 120),Z2036,Z2036⟩,⟨Z2791,Z6656,Z2791,Z2791⟩⟩,⟨⟨Z554,Z4547,Z7714,Z554⟩,⟨Z1414,(R Z5228 u106 106),Z1414,Z1414⟩,⟨Z2238,(R Z5688 u106 106),Z2238,Z2238⟩,⟨(R u60 Z3054 60),(R (R Z6777 u4 4) u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4773,Z7833,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z5328,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R (R Z5789 u103 103) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3491,(R (R Z6857 u4 4) u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3726,(R Z7335 u88 88),(R u1 Z99 1)⟩,⟨Z1127,Z4896,Z1127,Z1127⟩,⟨(R Z1841 u4 4),(R Z5464 u100 100),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u113 Z2612 113),Z6420,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4047 u63 63) u127 127),(R Z7639 u88 88),(R u16 Z373 16)⟩,⟨Z1321,(R (R Z5011 u63 63) u127 127),Z1321,Z1321⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z5582 u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2847,(R (R Z6720 u4 4) u68 68),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z572 16),(R Z4608 u120 120),Z7743,(R u16 Z572 16)⟩,⟨Z1430,(R Z5254 u120 120),Z1430,Z1430⟩,⟨(R u60 Z2254 60),(R Z5717 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6808 u4 4) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z931,(R Z4795 u120 120),Z931,Z931⟩,⟨(R u29 Z1564 29),(R (R Z5362 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2448 16),(R Z5823 u103 103),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3538,(R (R (R Z6873 u4 4) u64 64) u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3773,Z7377,(R u65 Z232 65)⟩,⟨Z1172,(R Z4933 u120 120),Z1172,Z1172⟩,⟨Z1947,(R Z5492 u106 106),Z1947,Z1947⟩,⟨(R (R Z2676 u120 120) u124 124),Z6496,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z469,(R (R Z4252 u63 63) u127 127),(R Z7661 u88 88),Z469⟩,⟨Z1349,(R Z5040 u106 106),Z1349,Z1349⟩,⟨Z2151,(R (R Z5613 u100 100) u120 120),Z2151,Z2151⟩,⟨(R u113 Z2933 113),(R (R Z6741 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4672 u63 63) u106 106) u127 127),Z7782,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1462 u124 124),(R Z5281 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2297 45),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,(R (R (R Z6825 u4 4) u68 68) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z980,Z4821,Z980,Z980⟩,⟨(R Z1655 u80 80),Z5388,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),(R Z5853 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3578,(R Z6973 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3842,(R (R Z7511 u64 64) u88 88),(R u78 Z287 78)⟩,⟨Z1206,(R Z4958 u103 103),Z1206,Z1206⟩,⟨Z1972,(R Z5532 u100 100),Z1972,Z1972⟩,⟨Z2750,Z6584,Z2750,Z2750⟩⟩,⟨⟨Z524,(R Z4439 u103 103),(R (R Z7681 u64 64) u88 88),Z524⟩,⟨Z1388,Z5206,Z1388,Z1388⟩,⟨Z2213,(R Z5648 u120 120),Z2213,Z2213⟩,⟨(R Z2994 u124 124),(R (R Z6758 u4 4) u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z776 u77 77),Z4738,Z7808,(R Z776 u77 77)⟩,⟨(R u93 Z1484 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R (R Z6841 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z1007,(R Z4849 u100 100),Z1007,Z1007⟩,⟨Z1735,(R (R (R Z5414 u63 63) u120 120) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R Z5988 u4 4) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3637,(R Z7107 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3707,Z7164,(R u1 Z41 1)⟩,⟨Z1101,(R (R Z4875 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1819,(R Z5450 u120 120),Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z6220,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z347,Z3999,Z7586,Z347⟩,⟨(R u29 Z1260 29),Z4993,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2040,(R (R Z5562 u103 103) u120 120),Z2040,Z2040⟩,⟨Z2806,(R Z6672 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z558,(R (R Z4559 u100 100) u103 103),Z7719,Z558⟩,⟨Z1418,Z5233,Z1418,Z1418⟩,⟨Z2242,Z5700,Z2242,Z2242⟩,⟨(R u60 Z3061 60),(R (R Z6795 u4 4) u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z894,(R Z4777 u106 106),Z7840,Z894⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5335,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5797 u106 106),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3498,(R (R Z6861 u4 4) u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R Z7339 u88 88),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R (R Z4903 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z5469 u100 100) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2616 113),Z6436,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4115,(R Z7645 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1328,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1328,Z1328⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z5593,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2856,(R (R Z6724 u4 4) u68 68),Z2856,Z2856⟩⟩,⟨⟨Z581,(R (R Z4623 u103 103) u106 106),Z7751,Z581⟩,⟨Z1440,(R Z5260 u103 103),Z1440,Z1440⟩,⟨(R u60 Z2258 60),(R Z5721 u120 120),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3158,(R (R Z6812 u4 4) u68 68),Z3158,Z3158⟩⟩,⟨⟨Z936,Z4801,Z936,Z936⟩,⟨(R u93 Z1581 93),(R Z5366 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,(R Z5830 u103 103),Z2469,Z2469⟩,⟨Z3545,(R (R (R Z6877 u4 4) u64 64) u68 68),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z257,Z3813,Z7389,Z257⟩,⟨Z1191,Z4940,Z1191,Z1191⟩,⟨Z1951,(R (R Z5498 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z6520,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4327,(R (R Z7666 u64 64) u88 88),(R u78 Z486 78)⟩,⟨Z1356,(R (R Z5046 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2159,(R Z5621 u120 120),Z2159,Z2159⟩,⟨(R u60 Z2947 60),(R (R Z6745 u4 4) u68 68),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4703,Z7792,(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1468 29),(R Z5286 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),(R Z5743 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6829 u4 4) u68 68),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z986,(R Z4828 u100 100),Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5397 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3594,Z6987,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u78 Z291 78),Z3859,Z7519,(R u78 Z291 78)⟩,⟨Z1210,Z4964,Z1210,Z1210⟩,⟨Z1976,Z5536,Z1976,Z1976⟩,⟨Z2759,Z6608,Z2759,Z2759⟩⟩,⟨⟨Z536,Z4464,(R (R Z7686 u64 64) u88 88),Z536⟩,⟨Z1393,Z5211,Z1393,Z1393⟩,⟨Z2219,Z5654,Z2219,Z2219⟩,⟨Z2999,(R (R Z6765 u4 4) u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z785 16),Z4742,(R Z7816 u64 64),(R u16 Z785 16)⟩,⟨(R u93 Z1489 93),(R Z5308 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R Z5772 u100 100) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R (R Z6845 u4 4) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4854,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5424 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2530 49),(R (R Z6004 u4 4) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3644,(R Z7115 u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z7137,(R u1 Z18 1)⟩,⟨Z1042,(R (R Z4860 u100 100) u103 103),Z1042,Z1042⟩,⟨Z1770,Z5432,Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R (R Z6024 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z3866,(R Z7556 u64 64),Z309⟩,⟨Z1215,(R (R Z4978 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2002,(R (R Z5544 u100 100) u106 106),Z2002,Z2002⟩,⟨(R Z2781 u120 120),Z6620,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z544,Z4507,Z7703,Z544⟩,⟨Z1407,Z5217,Z1407,Z1407⟩,⟨Z2229,(R (R Z5668 u100 100) u120 120),Z2229,Z2229⟩,⟨Z3045,(R (R Z6770 u4 4) u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u16 Z796 16),Z4749,(R Z7822 u64 64),(R u16 Z796 16)⟩,⟨(R u93 Z1497 93),(R Z5317 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3439,(R (R Z6850 u4 4) u68 68),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R Z7308 u88 88),(R u65 Z66 65)⟩,⟨Z1114,(R (R (R Z4882 u63 63) u103 103) u127 127),Z1114,Z1114⟩,⟨Z1826,(R Z5456 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z6287,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4015,(R Z7629 u64 64),(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),(R Z5002 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z5572,Z2045,Z2045⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6692,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z563,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7730,Z563⟩,⟨(R u60 Z1423 60),(R Z5240 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2247,(R Z5708 u100 100),Z2247,Z2247⟩,⟨(R u60 Z3072 60),(R (R Z6800 u4 4) u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z907,Z4784,(R Z7851 u64 64),Z907⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5345 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2393 45),(R Z5807 u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3527,(R (R Z6866 u4 4) u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z7351,(R u65 Z129 65)⟩,⟨Z1154,Z4926,Z1154,Z1154⟩,⟨Z1925,(R Z5477 u120 120),Z1925,Z1925⟩,⟨(R u60 Z2639 60),(R Z6472 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4219,(R (R Z7651 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1335,(R (R Z5028 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R Z5601 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2865 u64 64),(R (R Z6734 u4 4) u68 68),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z601,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7767 u64 64),Z601⟩,⟨Z1447,(R (R Z5267 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2264,(R (R Z5728 u103 103) u120 120),Z2264,Z2264⟩,⟨Z3183,(R (R (R Z6818 u4 4) u68 68) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z962,Z4808,Z962,Z962⟩,⟨Z1606,(R (R Z5375 u100 100) u106 106),Z1606,Z1606⟩,⟨(R Z2483 u80 80),(R (R (R Z5842 u63 63) u106 106) u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3566,(R (R (R Z6882 u4 4) u64 64) u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z276,Z3825,(R Z7501 u88 88),Z276⟩,⟨(R Z1198 u88 88),Z4947,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1961,Z1961⟩,⟨(R u113 Z2726 113),Z6540,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z499,(R Z4355 u120 120),(R Z7673 u88 88),Z499⟩,⟨Z1368,(R (R Z5056 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2197,(R Z5633 u106 106),Z2197,Z2197⟩,⟨(R u60 Z2961 60),(R (R Z6751 u4 4) u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4719 u63 63) u120 120) u127 127),Z7799,(R u16 Z729 16)⟩,⟨(R u29 Z1473 29),(R Z5292 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),(R (R Z5752 u63 63) u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3318,(R (R Z6834 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z993,(R Z4834 u120 120),Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5403,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z5956 u4 4) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,Z7059,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7149,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R (R Z4864 u100 100) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1791,Z5438,Z1791,Z1791⟩,⟨(R u113 Z2555 113),Z6120,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3875,(R Z7565 u64 64),Z328⟩,⟨Z1219,(R Z4983 u103 103),Z1219,Z1219⟩,⟨Z2033,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2033,Z2033⟩,⟨Z2785,Z6640,Z2785,Z2785⟩⟩,⟨⟨Z548,Z4519,Z7709,Z548⟩,⟨Z1411,Z5224,Z1411,Z1411⟩,⟨Z2235,Z5678,Z2235,Z2235⟩,⟨(R Z3049 u124 124),(R (R Z6774 u4 4) u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4770,Z7830,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5323 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),(R (R Z5784 u100 100) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3465,(R (R Z6854 u4 4) u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,Z7328,(R u65 Z70 65)⟩,⟨Z1119,(R (R (R Z4888 u63 63) u106 106) u127 127),Z1119,Z1119⟩,⟨Z1835,(R Z5460 u120 120),Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z6384,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z363,(R Z4035 u120 120),(R Z7636 u88 88),Z363⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨Z2049,(R Z5577 u120 120),Z2049,Z2049⟩,⟨Z2843,(R Z6712 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z568,(R Z4596 u106 106),Z7734,Z568⟩,⟨Z1427,(R (R Z5246 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2251,(R (R Z5713 u100 100) u120 120),Z2251,Z2251⟩,⟨(R u60 Z3076 60),(R (R (R Z6805 u4 4) u64 64) u68 68),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z923,Z4790,Z923,Z923⟩,⟨(R u29 Z1554 29),Z5352,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3533,(R (R Z6870 u4 4) u68 68),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3764,Z7358,(R u65 Z221 65)⟩,⟨Z1169,(R Z4930 u106 106),Z1169,Z1169⟩,⟨Z1943,(R Z5488 u106 106),Z1943,Z1943⟩,⟨(R u60 Z2648 60),(R (R Z6489 u64 64) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4245,(R Z7658 u88 88),(R u65 Z447 65)⟩,⟨Z1345,(R Z5036 u106 106),Z1345,Z1345⟩,⟨Z2138,(R (R Z5607 u63 63) u127 127),Z2138,Z2138⟩,⟨(R u113 Z2921 113),(R (R Z6738 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4667 u106 106),Z7774,(R Z614 u80 80)⟩,⟨Z1456,(R Z5278 u106 106),Z1456,Z1456⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R Z5733 u106 106),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨Z3205,(R (R (R Z6822 u4 4) u68 68) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z970,Z4815,Z970,Z970⟩,⟨Z1645,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1645,Z1645⟩,⟨(R Z2487 u80 80),(R (R Z5848 u106 106) u120 120),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3572,Z6950,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3829,(R Z7507 u88 88),(R u78 Z284 78)⟩,⟨Z1203,Z4955,Z1203,Z1203⟩,⟨Z1968,Z5521,Z1968,Z1968⟩,⟨Z2746,Z6560,Z2746,Z2746⟩⟩,⟨⟨Z518,Z4403,(R (R Z7677 u64 64) u88 88),Z518⟩,⟨Z1383,(R Z5201 u106 106),Z1383,Z1383⟩,⟨Z2210,(R Z5643 u120 120),Z2210,Z2210⟩,⟨Z2979,(R (R Z6755 u4 4) u68 68),Z2979,Z2979⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4735,Z7804,(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1480 29),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2313 109),(R Z5759 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R (R (R Z6838 u4 4) u64 64) u68 68),Z3331,Z3331⟩⟩,⟨⟨Z1000,(R Z4841 u103 103),Z1000,Z1000⟩,⟨Z1723,Z5410,Z1723,Z1723⟩,⟨Z2522,(R (R Z5976 u4 4) u68 68),Z2522,Z2522⟩,⟨Z3620,Z7066,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,Z7156,(R u65 Z28 65)⟩,⟨Z1091,Z4871,Z1091,Z1091⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5444 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2574,Z6155,Z2574,Z2574⟩⟩,⟨⟨Z334,Z3879,(R Z7574 u88 88),Z334⟩,⟨Z1224,Z4989,Z1224,Z1224⟩,⟨Z2037,(R (R Z5558 u63 63) u127 127),Z2037,Z2037⟩,⟨Z2794,Z6660,Z2794,Z2794⟩⟩,⟨⟨Z555,(R (R Z4551 u63 63) u127 127),Z7715,Z555⟩,⟨Z1415,Z5229,Z1415,Z1415⟩,⟨Z2239,(R (R (R Z5692 u63 63) u106 106) u127 127),Z2239,Z2239⟩,⟨(R u60 Z3055 60),(R (R (R Z6778 u4 4) u64 64) u68 68),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4774 u100 100),Z7834,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),Z5329,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5791 u103 103),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3493,(R (R Z6858 u4 4) u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R Z7336 u88 88),(R u1 Z100 1)⟩,⟨Z1131,(R (R Z4897 u63 63) u127 127),Z1131,Z1131⟩,⟨(R Z1843 u4 4),(R (R Z5465 u100 100) u103 103),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2613 113),Z6424,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z383,(R (R Z4048 u63 63) u127 127),(R Z7640 u88 88),Z383⟩,⟨Z1322,(R Z5016 u100 100),Z1322,Z1322⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R (R Z5583 u63 63) u120 120) u127 127),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2850,(R (R Z6721 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z575,Z4615,Z7745,Z575⟩,⟨(R u60 Z1431 60),(R (R Z5257 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2255,(R Z5718 u106 106),Z2255,Z2255⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6809 u4 4) u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z932,(R (R Z4798 u63 63) u127 127),Z932,Z932⟩,⟨(R u29 Z1565 29),(R Z5363 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),(R (R Z5824 u103 103) u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3540,(R (R Z6874 u4 4) u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3774,Z7381,(R u65 Z233 65)⟩,⟨Z1173,Z4935,Z1173,Z1173⟩,⟨Z1948,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1948,Z1948⟩,⟨(R (R Z2678 u100 100) u124 124),Z6504,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z475,(R (R Z4310 u63 63) u127 127),(R Z7662 u88 88),Z475⟩,⟨Z1353,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1353,Z1353⟩,⟨Z2156,(R Z5615 u100 100),Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R (R Z6742 u4 4) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4691 u63 63) u127 127),Z7783,(R u78 Z714 78)⟩,⟨(R Z1463 u124 124),Z5283,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2298 45),(R Z5739 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3306,(R (R (R Z6826 u4 4) u68 68) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z983,(R Z4822 u120 120),Z983,Z983⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5389 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z5856 u63 63) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3579,(R Z6975 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3847,Z7512,(R u78 Z288 78)⟩,⟨Z1207,Z4960,Z1207,Z1207⟩,⟨Z1973,Z5533,Z1973,Z1973⟩,⟨Z2753,Z6601,Z2753,Z2753⟩⟩,⟨⟨Z530,(R Z4444 u106 106),(R Z7682 u88 88),Z530⟩,⟨Z1389,(R (R Z5207 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2214,(R (R (R Z5649 u63 63) u120 120) u127 127),Z2214,Z2214⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6759 u4 4) u68 68),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z782 16),Z4739,(R Z7811 u64 64),(R u16 Z782 16)⟩,⟨(R u93 Z1485 93),(R Z5303 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,(R (R Z6842 u4 4) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z1017,Z4850,Z1017,Z1017⟩,⟨Z1736,(R (R Z5417 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R (R Z5992 u4 4) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,(R Z7111 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3708,Z7168,(R u1 Z42 1)⟩,⟨Z1102,(R (R Z4876 u103 103) u106 106),Z1102,Z1102⟩,⟨Z1820,Z5452,Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z6245 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4009 u100 100),Z7590,(R Z348 u103 103)⟩,⟨(R u29 Z1261 29),(R Z4994 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2041,Z2041⟩,⟨Z2810,Z6673,Z2810,Z2810⟩⟩,⟨⟨Z559,(R (R Z4563 u100 100) u106 106),Z7720,Z559⟩,⟨Z1419,(R (R Z5234 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2243,(R (R Z5701 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u60 Z3062 60),(R (R Z6796 u4 4) u68 68),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z897,Z4779,(R Z7841 u64 64),Z897⟩,⟨(R u93 Z1530 93),(R Z5336 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R (R Z5798 u106 106) u120 120),Z2382,Z2382⟩,⟨Z3500,(R (R (R Z6862 u4 4) u64 64) u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R Z7341 u88 88),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z4921,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5471 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6440,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z4119 u63 63) u127 127),(R Z7646 u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1329,(R Z5022 u106 106),Z1329,Z1329⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5597 u63 63) u127 127),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2859,(R (R Z6725 u4 4) u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u16 Z584 16),(R Z4631 u103 103),Z7754,(R u16 Z584 16)⟩,⟨Z1441,(R Z5261 u106 106),Z1441,Z1441⟩,⟨(R u60 Z2259 60),Z5723,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3179 u64 64),(R (R Z6813 u4 4) u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z941,Z4802,Z941,Z941⟩,⟨(R u93 Z1582 93),Z5368,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2472,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2472,Z2472⟩,⟨Z3546,(R (R Z6878 u4 4) u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z263,Z3816,Z7395,Z263⟩,⟨Z1193,Z4941,Z1193,Z1193⟩,⟨Z1953,(R Z5499 u120 120),Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6521,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,(R Z4331 u100 100),(R Z7667 u88 88),Z488⟩,⟨Z1357,(R Z5047 u120 120),Z1357,Z1357⟩,⟨Z2160,Z5623,Z2160,Z2160⟩,⟨(R u60 Z2949 60),(R (R Z6746 u4 4) u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4706 u63 63) u127 127),(R Z7793 u64 64),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1469 29),(R Z5287 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z5745,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z6830 u4 4) u68 68),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z988,Z4829,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5398 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5864 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3596,(R Z6991 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3860,(R Z7530 u64 64),(R u78 Z293 78)⟩,⟨Z1211,(R (R Z4965 u63 63) u127 127),Z1211,Z1211⟩,⟨Z1983,Z5537,Z1983,Z1983⟩,⟨Z2769,Z6609,Z2769,Z2769⟩⟩,⟨⟨Z539,(R (R Z4467 u63 63) u127 127),(R (R Z7687 u64 64) u88 88),Z539⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2220,(R Z5655 u103 103),Z2220,Z2220⟩,⟨(R u60 Z3002 60),(R (R Z6766 u4 4) u68 68),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4743 u103 103),Z7818,(R u16 Z786 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R (R (R (R Z5773 u63 63) u100 100) u106 106) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R (R Z6846 u4 4) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4855 u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z1761 u100 100),Z5425,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2531 49),(R (R Z6008 u4 4) u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,(R Z7116 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33070 ok33070)
