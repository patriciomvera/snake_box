import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s41291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248821441) (lf 1153022669072302092) (lf 57349)) (node (lf 6510092313) (lf 783720897659125804) (lf 1153055657374416952) (lf 6510092313)) (node (lf 4362543129) (lf 954846689658306584) (lf 4362543129) (lf 4362543129)) (node (lf 103971162662587912732344344) (lf 1130538755796418572) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 40133852209157) (lf 3326257) (lf 6789149498030877360148) (lf 40133852209157)) (node (lf 57727112241161) (lf 107215269314624) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564847) (lf 7379562415175108132908) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 138003205521456) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 3318163) (lf 882795691481890852) (lf 96216999387271)) (node (lf 1062952877763625100) (lf 8264898028930557345808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12101532535098123534344) (lf 819754093462863924) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742763) (lf 1152998479547695112) (lf 7315742763) (lf 7315742763))) (node (node (lf 100615582834835) (lf 878307490117713936) (lf 1153049059096592422) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 1008885487811346448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 954868679890862144) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 9076770936559321677832) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 3211529) (lf 9002983962463372509196) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 900827139535339566) (lf 9076861041537218084932) (lf 88255274378863047984037892)) (node (lf 864792845495894168) (lf 8264925063722461151272) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 1130504671472320532) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454789) (lf 3473723) (lf 7305793440084505690132) (lf 92918464454789)) (node (lf 92919941079177) (lf 1135017070347386952) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 1008900880974069804) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349))) (node (node (lf 79724190736521) (lf 3342697) (lf 1153029267752779812) (lf 79724190736521)) (node (lf 91277957943849737030778894) (lf 7379481334988652527632) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 738665108900970504) (lf 16980484331) (lf 16980484331))) (node (node (lf 48929945346057) (lf 774708756306296856) (lf 1062957271447273520) (lf 48929945346057)) (node (lf 9002839869819446395028) (lf 7527046284777389129752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 1135017065582346312) (lf 119311307530437) (lf 119311307530437)) (node (lf 974903) (lf 7231763265011608305676) (lf 974903) (lf 974903)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 891790796242944014) (lf 13221568645)) (node (lf 1368103) (lf 1008905279020367907) (lf 1153052359779008582) (lf 1368103)) (node (lf 2056363) (lf 7822284270745919422504) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1130531059885998102) (lf 8389369941) (lf 8389369941))) (node (node (lf 9597722763) (lf 3211591) (lf 1153052356423565332) (lf 9597722763)) (node (lf 3154485291) (lf 1008922877850550356) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 819750794927980590) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1130533263338471512) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3506553) (lf 9076897052742051069988) (lf 1220629)) (node (lf 35737416605737) (lf 7379517363785671557136) (lf 35737416605737) (lf 35737416605737)) (node (lf 12249052438445024641036) (lf 7527172402059630149686) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13503516619794991923246) (lf 9002758780282980319240) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715094462601) (lf 1008889885857439768) (lf 1099005860212703280) (lf 101715094462601)) (node (lf 101717107957911) (lf 7527082313574408159256) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 9298167936022699835476) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852597337) (lf 1153003977374351372) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 8560262105793049591822) (lf 2617434119)) (node (lf 127005875364007) (lf 1008906383028650038) (lf 1153051262549065832) (lf 127005875364007)) (node (lf 12685058221) (lf 6641611587432091074604) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 1130538757407031332) (lf 778327) (lf 778327))) (node (node (lf 112711552835717) (lf 3391829) (lf 8560262110191096102934) (lf 112711552835717)) (node (lf 59926672416781) (lf 7084234350616960499728) (lf 59926672416781) (lf 59926672416781)) (node (lf 109964519030918) (lf 7822338317239982850094) (lf 109964519030918) (lf 109964519030918)) (node (lf 16577847527) (lf 140754334629998) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 3506559) (lf 9076626837863919976486) (lf 117110136283269)) (node (lf 16308936883) (lf 7822320286348798918672) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879339913230) (lf 9298113876334496874550) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 9076626821371245559816) (lf 7852679251) (lf 7852679251))) (node (node (lf 1279072875734794252) (lf 900812289282998307) (lf 8560181064089500958776) (lf 1279072875734794252)) (node (lf 31339772813353) (lf 8265006119719660945432) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603545) (lf 1130537656016338952) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088509751603462204) (lf 1153012773467504652) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 8707745985290935238668) (lf 1138821)) (node (lf 319523) (lf 878307491996762156) (lf 8707755023276515573828) (lf 319523)) (node (lf 101717107974313) (lf 1134990677303279640) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622395033) (lf 1130504671069667342) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 40134926082057) (lf 3391797) (lf 891794094777827348) (lf 40134926082057)) (node (lf 31338833158153) (lf 1008913531800387648) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362543153) (lf 864785692227010604) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 138005084799024) (lf 1925351) (lf 1925351))) (node (node (lf 783705509597364358) (lf 3490145) (lf 1062939679261065252) (lf 783705509597364358)) (node (lf 61026184060971) (lf 6715389541134645952528) (lf 61026184060971) (lf 61026184060971)) (node (lf 110514274869385) (lf 7527136372163099492404) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 6789068426640514777096) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 954852740864573456) (lf 9076897053841562697766) (lf 12282159251)) (node (lf 134702591025331) (lf 6641584554839210524696) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972369429) (lf 1135012667535835200) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 9003056017858387312648) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409359877) (lf 3358987) (lf 9076842996352382992396) (lf 1409359877)) (node (lf 125905692598437) (lf 1008913530592428078) (lf 1153056757691367492) (lf 125905692598437)) (node (lf 516139) (lf 810740297138339880) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1130531059751780372) (lf 1827019) (lf 1827019))) (node (node (lf 110511187435657) (lf 3375425) (lf 7969885233938512265236) (lf 110511187435657)) (node (lf 128104447402121) (lf 1008918473160097859) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630403) (lf 1135001672419557420) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1130534361507938372) (lf 7315693605) (lf 7315693605))) (node (node (lf 79724123619464) (lf 3342701) (lf 9076689887159191650340) (lf 79724123619464)) (node (lf 855780147877691534) (lf 8264925050528321617936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107668906121) (lf 954862082821095476) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484325) (lf 8560027915313891016712) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 810737553325326360) (lf 1044943972181000240) (lf 5972893717)) (node (lf 31339772698647) (lf 8264916047727113371672) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 1008918473160114252) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577872102) (lf 8781289767206029213708) (lf 16577872102) (lf 16577872102)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 1107963581577953294) (lf 11074183301)) (node (lf 56628540203047) (lf 1135006073083625524) (lf 8781695132953935151192) (lf 56628540203047)) (node (lf 4362575917) (lf 7822320299542938452008) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 1130538756467507222) (lf 1024093) (lf 1024093))) (node (node (lf 1155085) (lf 3342663) (lf 738672805482364950) (lf 1155085)) (node (lf 11745468587) (lf 123151745466435) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 7379562416274619760686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 140754334449752) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704458261) (lf 3375485) (lf 882796790993518630) (lf 5704458261)) (node (lf 91880723694654925561987088) (lf 819734302790434832) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15906480325) (lf 8265042165009354391606) (lf 15906480325) (lf 15906480325)) (node (lf 16040960233) (lf 882780298319101960) (lf 16040960233) (lf 16040960233))) (node (node (lf 119307280490633) (lf 1134996726496591896) (lf 1108015258624950320) (lf 119307280490633)) (node (lf 135802102669463) (lf 9297969744653746339864) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 1130484879457419272) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693418338862825560) (lf 7305649320498383061004) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 10134560903) (lf 3375401) (lf 1153049057485979662) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 1135014320695902262) (lf 1153056760107286632) (lf 8486322021408760414342)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 1130511269750145062) (lf 6510338137) (lf 6510338137))) (node (node (lf 918828891648401546) (lf 3408215) (lf 1153049058022850582) (lf 918828891648401546)) (node (lf 90673421238059478307651596) (lf 7822104113566684741648) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 954858784151945262) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230218758660702340) (lf 878285499884830736) (lf 8781532975879558823974) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 918813494055895056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101173905) (lf 7527172407557188288576) (lf 15101173905) (lf 15101173905)) (node (lf 16577880275) (lf 8560172030501967134728) (lf 16577880275) (lf 16577880275))) (node (node (lf 14899396750) (lf 92369916117032) (lf 9002983986652628320312) (lf 14899396750)) (node (lf 35737953558553) (lf 900803494129762328) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401673) (lf 1130485979237498892) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131196) (lf 972854491231944716) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 8560181039900245147660) (lf 1138823)) (node (lf 1368227) (lf 1008900885470511148) (lf 8707836088069808390212) (lf 1368227)) (node (lf 101717107875993) (lf 7084324435803647606824) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311240331416) (lf 1130531059349127182) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 140747420860436) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 918844288233209928) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115624304824) (lf 7822320301741961707564) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854093) (lf 3228003) (lf 140748494602276) (lf 26939175854093)) (node (lf 61026184060943) (lf 774698305979777040) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906183) (lf 8265006135112823734324) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478765) (lf 9002677715489687502856) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1677910037) (lf 1008895936393117712) (lf 1062950674377408560) (lf 1677910037)) (node (lf 134702859493557) (lf 7527028270378879615000) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 9298077857433082495048) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 9076861008551869251592) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 1153051256375050252) (lf 2483134469)) (node (lf 99517413499013) (lf 878301994975412276) (lf 9002983994349209714758) (lf 99517413499013)) (node (lf 1548467) (lf 9297969753449839362088) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130538756333289492) (lf 2056395) (lf 2056395))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 9002983966861419020308) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 5772001347) (lf 128105521160329) (lf 128105521160329)) (node (lf 46734412161093) (lf 7527082325669036064814) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 1130522267014070342) (lf 15906709733) (lf 15906709733))) (node (node (lf 5570224147) (lf 3285391) (lf 9002983975657512042532) (lf 5570224147)) (node (lf 1071961176664227982) (lf 7379508356586416799760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5302214667) (lf 9298167918430513791028) (lf 5302214667) (lf 5302214667)) (node (lf 15906480301) (lf 1153011673687425032) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410057) (lf 878307490654584856) (lf 140750776483888) (lf 3825410057)) (node (lf 65425170161703) (lf 7084333434206809341976) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330671253) (lf 1008918473160179788) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577773750) (lf 666609713886167052) (lf 16577773750) (lf 16577773750)))) (node (node (node (lf 1105927) (lf 3178789) (lf 7305793436785970806798) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 878307492667850806) (lf 8781713147352444665944) (lf 88859811120682653817520134)) (node (lf 499765) (lf 7822338313941447966760) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 1130504672546062372) (lf 14832804045) (lf 14832804045))) (node (node (lf 5167751181) (lf 3457357) (lf 7305658333195195957270) (lf 5167751181)) (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 47834058006599) (lf 864786791738638382) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1130538761970434152) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704687637) (lf 3473789) (lf 1098969576328527910) (lf 5704687637)) (node (lf 11215908654132547092496) (lf 7527136352371890192400) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130305886822541) (lf 918834385313693750) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958121) (lf 1062924286098276360) (lf 1958121) (lf 1958121))) (node (node (lf 972861642219094152) (lf 878296496611885096) (lf 140753863868464) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 819738700836945944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 137997836484616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693417238545760312) (lf 9076536751577721241612) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 675621311187435540) (lf 11208351879)) (node (lf 31338833174565) (lf 918841539252813888) (lf 1153055660864077932) (lf 31338833174565)) (node (lf 4228309039) (lf 810742496161595436) (lf 4228309039) (lf 4228309039)) (node (lf 15101305049) (lf 1130533259983028262) (lf 15101305049) (lf 15101305049))) (node (node (lf 43433863553039) (lf 3178841) (lf 6789149506826970382372) (lf 43433863553039)) (node (lf 103915460010125) (lf 6346436645261274316816) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745223) (lf 8265096203806836424750) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274537) (lf 6789032397843495747592) (lf 7047274537) (lf 7047274537))) (node (node (lf 30238247673875) (lf 783715955024183312) (lf 1153030367398641702) (lf 30238247673875)) (node (lf 29140480991253) (lf 9298077826646756917264) (lf 29140480991253) (lf 29140480991253)) (node (lf 1646737) (lf 8265042170506912530496) (lf 1646737) (lf 1646737)) (node (lf 2007157) (lf 7969885227341442498568) (lf 2007157) (lf 2007157))) (node (node (lf 204817) (lf 107213658701864) (lf 9076843020541638803512) (lf 204817)) (node (lf 35737953542185) (lf 7822338305145354944536) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 1130504670935449612) (lf 6510288981) (lf 6510288981)) (node (lf 210014640652382) (lf 1098955282677366796) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1153030365653811212) (lf 1204363)) (node (lf 29140078370853) (lf 810743601377476654) (lf 1153040265016705092) (lf 29140078370853)) (node (lf 106115288604825) (lf 6715398561528040243240) (lf 106115288604825) (lf 106115288604825)) (node (lf 778315) (lf 1130485979774369812) (lf 778315) (lf 778315))) (node (node (lf 92918464454791) (lf 3506487) (lf 8707691946493453205524) (lf 92918464454791)) (node (lf 89464347826477860678582308) (lf 109964249710664) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140750441922744) (lf 918828887755554860) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819))) (node (node (lf 1140957193) (lf 3178857) (lf 9002839860469435924516) (lf 1140957193)) (node (lf 91277957943850287122169894) (lf 9297933711458680799248) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012101) (lf 8265042163909842763828) (lf 15638012101) (lf 15638012101)) (node (lf 68726792233005) (lf 8707538817509052563464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1677910025) (lf 1134996725959720976) (lf 140749836845104) (lf 1677910025)) (node (lf 134702322458773) (lf 6641602569237720039448) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 954873077937373256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1153055654153191432) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 747675606690611214) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 900827139937992756) (lf 9076843028238220197958) (lf 8412526040113757855906)) (node (lf 1564843) (lf 8264961092519480180776) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130504671606538262) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399556) (lf 3260741) (lf 1153049057888632852) (lf 7379454317793767399556)) (node (lf 8560118005452542083208) (lf 138546787237955) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681079912863791333380) (lf 9297969756748374245422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3375481) (lf 9076843009546522525732) (lf 12013723795)) (node (lf 26941189365777) (lf 810727103535677456) (lf 26941189365777) (lf 26941189365777)) (node (lf 1053954476615417994) (lf 7822284278442500816950) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 7305658325498614562824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84628054252196339615170568) (lf 107212584894488) (lf 1098997064119550000) (lf 84628054252196339615170568)) (node (lf 93696104703966975552176150) (lf 8264925054926368129048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 123151745466446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913337) (lf 9076464693983683182604) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 7969885230639977381902) (lf 4764803079)) (node (lf 127005338443943) (lf 100066497577014) (lf 1153052360986968152) (lf 127005338443943)) (node (lf 1024061) (lf 9298113868637915480104) (lf 1024061) (lf 1024061)) (node (lf 6510338135) (lf 1130531060825522212) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835723) (lf 3408207) (lf 140747555078166) (lf 112711552835723)) (node (lf 26941055131661) (lf 6346364587667236257808) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834057990151) (lf 7822320302841473335342) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 1130538762238869612) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 3383707) (lf 7969822193439333613606) (lf 117110136283283)) (node (lf 3691405331) (lf 8265006115321614434320) (lf 3691405331) (lf 3691405331)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 2105581) (lf 7231952413996934955016) (lf 2105581) (lf 2105581))) (node (node (lf 172045) (lf 819747502097350696) (lf 8560172056890246201400) (lf 172045)) (node (lf 9076653869361651826838) (lf 7527136356769936703512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1130522262853320712) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 7305658327697637818380) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 26940786663433) (lf 954868679756505152) (lf 1153056760509939822) (lf 26940786663433)) (node (lf 12953575599) (lf 7379517379178834346028) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 140754334040102) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9961593105863934074886) (lf 3440987) (lf 9002758795676143108132) (lf 9961593105863934074886)) (node (lf 1062952877763674276) (lf 7527028265980833103888) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933166948361) (lf 9298167915131978907694) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241449) (lf 8559919828922833928200) (lf 15638241449) (lf 15638241449))) (node (node (lf 10256632912558071889926) (lf 878301992559493136) (lf 9002983976757023670310) (lf 10256632912558071889926)) (node (lf 64325255864341) (lf 1134986279256702992) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 8265060184905422045248) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 1153030365385375752) (lf 8389566549) (lf 8389566549))) (node (node (lf 794641) (lf 1008913530189774888) (lf 9003083065844430651448) (lf 794641)) (node (lf 3825639465) (lf 954846689524039704) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 1130531059214909452) (lf 5973385241) (lf 5973385241)) (node (lf 1720439936224313406) (lf 8560117989505461846028) (lf 1720439936224313406) (lf 1720439936224313406)))))) (node (node (node (node (node (lf 155659) (lf 141304157438144) (lf 7305793435686459179020) (lf 155659)) (node (lf 6510092305) (lf 810742501865848876) (lf 1153056756886061112) (lf 6510092305)) (node (lf 3825541145) (lf 8265096191712208519192) (lf 3825541145) (lf 3825541145)) (node (lf 123709622493385) (lf 140754333827084) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 22541666230281) (lf 3277107) (lf 7969741118750436147220) (lf 22541666230281)) (node (lf 31339370061861) (lf 1008911876090232867) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 138004279394352) (lf 1990885) (lf 1990885))) (node (node (lf 11745239183) (lf 3375457) (lf 891802890870849572) (lf 11745239183)) (node (lf 1433647) (lf 9297915697060171284496) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 819754093999734836) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 9076437670186895654920) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 900809545336029200) (lf 9076861025044543668262) (lf 10268893319)) (node (lf 93091568007182266614972436) (lf 1134986279256768528) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16309182611) (lf 8265096213702441074752) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 1153040260990173192) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 9076770938758344933388) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 95663283527726) (lf 1153051260133146692) (lf 88255274414891845003001860)) (node (lf 864792845361676440) (lf 6715425583125804515368) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 1130511268542185492) (lf 1810635) (lf 1810635))) (node (node (lf 92919001325701) (lf 3506491) (lf 7969876226739257507860) (lf 92919001325701)) (node (lf 128104447402149) (lf 954875276826345539) (lf 128104447402149) (lf 128104447402149)) (node (lf 614467) (lf 954857684774584364) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1130522266879852612) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956877) (lf 3195245) (lf 7969885242734605287460) (lf 9731956877)) (node (lf 96218744414351) (lf 7527055287578597376016) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638143177) (lf 98961818501172) (lf 15638143177) (lf 15638143177)) (node (lf 15906726061) (lf 6789140484234552836104) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846103) (lf 878296495538143256) (lf 1107993268392067120) (lf 48932092846103)) (node (lf 9002857884217955877012) (lf 774702704026288152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 9298167929425630068808) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986667575) (lf 7305550241306580729868) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 972855590743572494) (lf 10000375941)) (node (lf 30239724216359) (lf 1008905283517022260) (lf 9076897071433748742214) (lf 30239724216359)) (node (lf 1126004373065187498) (lf 864783493203755048) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761941) (lf 1130533258909286422) (lf 761941) (lf 761941))) (node (node (lf 11476787339) (lf 3227975) (lf 9076897043945958047764) (lf 11476787339)) (node (lf 3020251147) (lf 1135023665269669972) (lf 3020251147) (lf 3020251147)) (node (lf 117111747289221) (lf 819750795464851502) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1130534362850115672) (lf 15369543845) (lf 15369543845))) (node (node (lf 3556941843) (lf 3539321) (lf 1153055656032239652) (lf 3556941843)) (node (lf 26941055115281) (lf 7527091316375616405520) (lf 26941055115281) (lf 26941055115281)) (node (lf 12249124504285601153036) (lf 900819986267308086) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 9076545756577952743432) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507017) (lf 1008895936929988632) (lf 1108013059601662000) (lf 119307280507017)) (node (lf 105015777091751) (lf 810731501045317656) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 1135030259721961558) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597305) (lf 738667307924226060) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 8707836058382994440206) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 1008906378532118582) (lf 1153052362060709992) (lf 6715398561535624495238)) (node (lf 16980091061) (lf 7084333445201925619756) (lf 16980091061) (lf 16980091061)) (node (lf 778319) (lf 140754334023716) (lf 778319) (lf 778319))) (node (node (lf 774698310208405636) (lf 3424597) (lf 8707836062781040951318) (lf 774698310208405636)) (node (lf 59926403915789) (lf 7379382255796850196496) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 918829987267182638) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1130538762775740532) (lf 16040911047) (lf 16040911047))) (node (node (lf 810731505810817156) (lf 3539327) (lf 1153022670817132582) (lf 810731505810817156)) (node (lf 12282388627) (lf 900799096083251216) (lf 12282388627) (lf 12282388627)) (node (lf 15101173961) (lf 1008906378532274230) (lf 15101173961) (lf 15101173961)) (node (lf 16577896691) (lf 1153022668803866632) (lf 16577896691) (lf 16577896691))) (node (node (lf 12819030159) (lf 900827139132686376) (lf 9076689898154307928120) (lf 12819030159)) (node (lf 31339772813337) (lf 9298023787849274884120) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 1130538755527983112) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719085) (lf 828739301008605196) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 9076680866765797359628) (lf 1204357)) (node (lf 352291) (lf 900814494413422636) (lf 9076689904751377694788) (lf 352291)) (node (lf 101717107974297) (lf 9298167903037351002136) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866671304) (lf 1130511268139532302) (lf 123159866671304) (lf 123159866671304))) (node (node (lf 79790579942186610048679940) (lf 3424565) (lf 972858889278455828) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 1135012670153392192) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 8265006130714777223212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 138005219033136) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3514795) (lf 1071946878650023972) (lf 1187857)) (node (lf 26941189316623) (lf 7084324422609508073488) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270279) (lf 864790089736650804) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 7969660047360073564168) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 954870333050617872) (lf 1153055656166457382) (lf 12282159239)) (node (lf 134702322573477) (lf 6715371531134182948888) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 9298167925027583557696) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 9076842994153359736840) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 1153049057351761932) (lf 2483101701)) (node (lf 99517145063557) (lf 1135002774548742190) (lf 8560262136579375169606) (lf 99517145063557)) (node (lf 417835) (lf 7822230227550390878248) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130533258775068692) (lf 2056415) (lf 2056415))) (node (node (lf 110512261177481) (lf 3408193) (lf 8560181044298291658772) (lf 110512261177481)) (node (lf 101716168319113) (lf 1008918479804039244) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3162479) (lf 1153030367264423972) (lf 1204243)) (node (lf 1071961176664260774) (lf 9297942718657935556624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262138234951729288) (lf 8265096207105371308084) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 8707601867903835865096) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 1062958370958917680) (lf 31337759285257)) (node (lf 65424767508519) (lf 9297933715856727310360) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 1135019264605536332) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259766) (lf 9076437672385918910476) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 140747018207246) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 1135014320561684532) (lf 9003056061838852423768) (lf 88858040197222780681601030)) (node (lf 532541) (lf 900812290222784552) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 140754333909014) (lf 15101305045) (lf 15101305045))) (node (node (lf 3020038157) (lf 3457353) (lf 7305649325995941199894) (lf 3020038157)) (node (lf 11611234443) (lf 123158389325910) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 7527136368864564609070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801155093) (lf 3391869) (lf 972868784883105830) (lf 46732801155093)) (node (lf 11215908654132681343016) (lf 8264961079325340647440) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13758931085) (lf 9298059833138968330294) (lf 13758931085) (lf 13758931085)) (node (lf 17248936173) (lf 891787497708060680) (lf 17248936173) (lf 17248936173))) (node (node (lf 119309428007061) (lf 1134990677303123992) (lf 1108016358136594480) (lf 119309428007061)) (node (lf 100617327796375) (lf 7084369463003828371480) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 1130485978969063432) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693418338862825528) (lf 7969732107153134878732) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 9076861011850404134926) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 900825483422752832) (lf 9076870070726705397868) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 6715425585324827770924) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 1130512369261789222) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891447050372) (lf 3424599) (lf 9076861016248450646038) (lf 918828891447050372)) (node (lf 90673421238057828838834188) (lf 684626313969074192) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964805) (lf 95663283617838) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 5534653800828964536328) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087049461892) (lf 756694357259911184) (lf 1153029267886997542) (lf 954862087049461892)) (node (lf 1482805) (lf 7822338300747308433424) (lf 1482805) (lf 1482805)) (node (lf 1679505) (lf 900825483825446976) (lf 1679505) (lf 1679505)) (node (lf 16577880243) (lf 8707745983091911983112) (lf 16577880243) (lf 16577880243))) (node (node (lf 14899724438) (lf 107213658636328) (lf 9076770962947600744504) (lf 14899724438)) (node (lf 4362543159) (lf 8265042148516679974936) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 1130493675819008012) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345000124) (lf 1044912086343614476) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8707754992490189996044) (lf 1204359)) (node (lf 1400995) (lf 1008900880973979692) (lf 8781623064364780814404) (lf 1400995)) (node (lf 106115288703145) (lf 7379472340983537303592) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866572952) (lf 1130534357884059662) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 79791760605869320014209030) (lf 3408183) (lf 7231952420594004721684) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 954873085252239432) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231151800) (lf 900814489246040108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1130522266074546232) (lf 1925315) (lf 1925315))) (node (node (lf 1140973577) (lf 3260771) (lf 7969822192339821985828) (lf 1140973577)) (node (lf 61026049810471) (lf 7822194185559232315408) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125705) (lf 9298023803242437673012) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792429645) (lf 6124994647185017716744) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13745439023113) (lf 1008885487811190800) (lf 1071957873766367280) (lf 13745439023113)) (node (lf 101716973625493) (lf 7822176175558769311768) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 109956934778952) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513849524) (lf 1153051256106614792) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 1153055654421626892) (lf 4630618117)) (node (lf 125906229502117) (lf 864790095440904244) (lf 9076770970644182138950) (lf 125906229502117)) (node (lf 1548459) (lf 7084369471799921393704) (lf 1548459) (lf 1548459)) (node (lf 1126021967398977738) (lf 140754333892628) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 7379454313395251101828) (lf 3178821) (lf 9076770943156391444500) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 13086933070) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 42336097181701) (lf 810743595673223214) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3342703) (lf 9076770951952484466724) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 7527082309176361648144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 7379562420672666271798) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 747672308155727880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972893705) (lf 900803493190197272) (lf 1044953867785797680) (lf 5972893705)) (node (lf 65424633159703) (lf 7379481339386699038744) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 9298167931624653324364) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 6789068428839538032652) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 7969876223440722624526) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 900819991971561526) (lf 9076861052532334362712) (lf 88859811120685952352403462)) (node (lf 8389107765) (lf 8265060171711282511912) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130511269615927332) (lf 16980353237) (lf 16980353237))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 972859988790083606) (lf 81000834017446539126980612)) (node (lf 15771984011) (lf 1135030259721961539) (lf 15771984011) (lf 15771984011)) (node (lf 43435608825863) (lf 8265006131814288850990) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986798663) (lf 140754334580840) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 1107976775717486630) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 864770298527350800) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 8265060179407863906358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105583) (lf 1098953083654111240) (lf 2105583) (lf 2105583))) (node (node (lf 972878684850667668) (lf 783718705078321192) (lf 140753998102576) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 8264961083723387158552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1130504670667014152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 1153011673955860492) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 6125057704176870785044) (lf 13355835527)) (node (lf 22542605918217) (lf 105564055650368) (lf 1153056760375722092) (lf 22542605918217)) (node (lf 516151) (lf 810742496698466348) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 1130534359494672422) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9961448974183116652550) (lf 3211609) (lf 7969741127546529169444) (lf 9961448974183116652550)) (node (lf 130304812884133) (lf 6420223621556246741008) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964745) (lf 9298113871936450363438) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047028777) (lf 7231754255613330292744) (lf 7047028777) (lf 7047028777))) (node (node (lf 47832447000599) (lf 810737552788455440) (lf 8560262118987189125158) (lf 47832447000599)) (node (lf 64324987412501) (lf 954842291477528592) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843345) (lf 9298059838636526469184) (lf 1843345) (lf 1843345)) (node (lf 8389566579) (lf 8560181037701221892104) (lf 8389566579) (lf 8389566579))) (node (node (lf 532505) (lf 1008898681950502947) (lf 1153049060304551992) (lf 532505)) (node (lf 35737953542169) (lf 918817892639277080) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 1130511268005314572) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652350) (lf 1107962482066325516) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 8560262104693537964044) (lf 1335435)) (node (lf 55528357437477) (lf 819750800632234030) (lf 8707908145663846449220) (lf 55528357437477)) (node (lf 864792845495992488) (lf 7084333443002902364200) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 1130493676355878932) (lf 680011) (lf 680011))) (node (node (lf 92919001325703) (lf 3277113) (lf 9002839851673342902292) (lf 92919001325703)) (node (lf 89464347826477860678582280) (lf 1008916274136809539) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140750441906360) (lf 8265060173910305767468) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 1130537659237564472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175837705) (lf 3211625) (lf 9076626836764408348708) (lf 26939175837705)) (node (lf 91277957880799342247591950) (lf 6641611572038928285712) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13490495625) (lf 9298059832039456702516) (lf 13490495625) (lf 13490495625)) (node (lf 13429788191944845590604) (lf 9076473698983914684424) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3825410071) (lf 1134986279256612880) (lf 891820483057057840) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 6715389545532692463640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974963) (lf 1153056753664835592) (lf 974963) (lf 974963)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 7969741115451901263886) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 98966985883700) (lf 1153049061244076102) (lf 8412490009117514285188)) (node (lf 2056383) (lf 7379562412976084877352) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1130511268676403222) (lf 8389402717) (lf 8389402717))) (node (node (lf 1138699) (lf 3293509) (lf 9003074038853966594068) (lf 1138699)) (node (lf 1044936279962468488) (lf 116554004594755) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 97926681115941660810297348) (lf 7084369475098456277038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 3408249) (lf 1153049058962374692) (lf 14161207443)) (node (lf 35737416622121) (lf 8264952072126085890064) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679437) (lf 864791189785149494) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 954870333587488792) (lf 1108004263508508720) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 9297942723055982067736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 1135030259721961550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986815065) (lf 1153002877862707212) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 8560181040999756775438) (lf 1543626759)) (node (lf 100616656707719) (lf 100061330038838) (lf 9076897081329353392216) (lf 100616656707719)) (node (lf 12953559221) (lf 1008898681950879784) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 1130533259848810532) (lf 6510338127) (lf 6510338127))) (node (node (lf 95117487743109) (lf 3457359) (lf 7969876227838769135638) (lf 95117487743109)) (node (lf 59926672416811) (lf 6420151563962208682000) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217785703672605851654) (lf 900815588757667886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 140754334613612) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190661) (lf 3408255) (lf 8560118003799113007142) (lf 99516071190661)) (node (lf 92487031301390908245950482) (lf 9298023783451228373008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920488879339946054) (lf 1135007169977630774) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2105577) (lf 7305739390291907379208) (lf 2105577) (lf 2105577))) (node (node (lf 761877) (lf 878301994170105896) (lf 9076680890955053170744) (lf 761877)) (node (lf 9076653868811560468630) (lf 864774696573861912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1130531058946473992) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585663037532) (lf 7969741114352389636108) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1122313) (lf 3178801) (lf 8707601874500905631764) (lf 1122313)) (node (lf 57727649128487) (lf 954870336271843392) (lf 1153056760912593012) (lf 57727649128487)) (node (lf 1581247) (lf 7822239236948668891180) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 138001057775664) (lf 843877) (lf 843877))) (node (node (lf 9731956875) (lf 3473755) (lf 9076545771971115532324) (lf 9731956875)) (node (lf 1062944631225090188) (lf 756683907470262288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729259970569) (lf 7084369478396991160372) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638012073) (lf 8707493781512778776584) (lf 15638012073) (lf 15638012073))) (node (node (lf 10256777027746147745798) (lf 864770297587589136) (lf 9076770953051996094502) (lf 10256777027746147745798)) (node (lf 64324987297813) (lf 954842291611795472) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 954868679756595264) (lf 7718232147) (lf 7718232147)) (node (lf 8389566517) (lf 8560262102494514708488) (lf 8389566517) (lf 8389566517))) (node (node (lf 794689) (lf 1134999476013858856) (lf 9076870042139403075640) (lf 794689)) (node (lf 3825639449) (lf 83568655712280) (lf 3825639449) (lf 3825639449)) (node (lf 6510288969) (lf 1130533258238197772) (lf 6510288969) (lf 6510288969)) (node (lf 17249050849) (lf 8707691942095406694412) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 7969876222341210996748) (lf 77978150488493595035746308)) (node (lf 1297089473536000016) (lf 819749701120606252) (lf 7969885260326791331908) (lf 1297089473536000016)) (node (lf 94298575369917379513745432) (lf 9298113859841822457880) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709622493337) (lf 1130494775464869902) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 40133852274697) (lf 3326259) (lf 9002758786880050085908) (lf 40133852274697)) (node (lf 26940786647049) (lf 1008911880586788928) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592305) (lf 864785691690139692) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 138004547862576) (lf 1876163) (lf 1876163))) (node (node (lf 11745222795) (lf 3408225) (lf 972867685371478052) (lf 11745222795)) (node (lf 26941189349415) (lf 6420241635954756255760) (lf 26941189349415) (lf 26941189349415)) (node (lf 119310502125765) (lf 8264961099116549947444) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 1152999579059339272) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282175639) (lf 900799095143686160) (lf 9076870032243798425638) (lf 12282175639)) (node (lf 93091568025198314593222676) (lf 9298167898639304491024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089987672217763986) (lf 9298113881832055013440) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139104664576181) (lf 8707908112678497615880) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1089541) (lf 3293449) (lf 1153040261258608652) (lf 1089541)) (node (lf 99517413531813) (lf 1008901984982138926) (lf 1153052359644790852) (lf 99517413531813)) (node (lf 499763) (lf 7084360464600666636328) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 1130512368053829652) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370117) (lf 3522875) (lf 8560172037099036901396) (lf 110511187370117)) (node (lf 101716168335497) (lf 112155958018115) (lf 101716168335497) (lf 101716168335497)) (node (lf 680003) (lf 8265096202707324796972) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956873) (lf 3244397) (lf 8560181053094384680996) (lf 9731956873)) (node (lf 131404458746023) (lf 7822203192758487072784) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564270217) (lf 1008905279020580916) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639725) (lf 7305649318299359805448) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677893641) (lf 783715955561054232) (lf 140750642249776) (lf 1677893641)) (node (lf 9002857885867424645268) (lf 7822194189957278826520) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 954875276826361932) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896983) (lf 8559928838321111941132) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 1044913185855242254) (lf 11074117765)) (node (lf 56628003282983) (lf 1008905279020490804) (lf 1153056757825585222) (lf 56628003282983)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1130534358420930582) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3260743) (lf 1153055654958497812) (lf 13624270987)) (node (lf 3154468875) (lf 1135023662652096579) (lf 3154468875) (lf 3154468875)) (node (lf 8412670172896167502018) (lf 8264961095818015064110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 1130537661385048152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5704425491) (lf 3187075) (lf 1153056755543883812) (lf 5704425491)) (node (lf 35737416605713) (lf 819734302253563920) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758980293) (lf 7822320307239519846454) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 1153012773199069192) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007063) (lf 1008889885857701912) (lf 140753058463792) (lf 119309428007063)) (node (lf 101717107859607) (lf 810731501582188568) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1130480481410842632) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852466233) (lf 6789140486433576091660) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 8781623034677966864398) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 1008913531129298998) (lf 9076897090125446414440) (lf 8486322024707362447522)) (node (lf 16980091053) (lf 7822203208151649861676) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 137999849750566) (lf 1843423) (lf 1843423))) (node (node (lf 918813498284261508) (lf 3539285) (lf 9076770944255903072278) (lf 918813498284261508)) (node (lf 90671650296583557193433100) (lf 7526956208386795044880) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 8265060175009817395246) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 140754334679156) (lf 16040911015) (lf 16040911015))) (node (node (lf 954846693886673028) (lf 123158389325859) (lf 7305793449980110340134) (lf 954846693886673028)) (node (lf 16308953267) (lf 8265042144118633463824) (lf 16308953267) (lf 16308953267)) (node (lf 1679561) (lf 1135007169977696310) (lf 1679561) (lf 1679561)) (node (lf 16443662547) (lf 7305793433487435923464) (lf 16443662547) (lf 16443662547))) (node (node (lf 14966513807) (lf 918826693899681832) (lf 1153030368606601272) (lf 14966513807)) (node (lf 3825655861) (lf 7527172385566955733016) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 140754333794312) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719069) (lf 882782497342357516) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1153029266142167052) (lf 1335429)) (node (lf 417827) (lf 900827139401121836) (lf 1153030369411907652) (lf 417827)) (node (lf 106115288719529) (lf 6420241649148895789096) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627771322520) (lf 1130512367651176462) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 79791760533807327459983364) (lf 3473717) (lf 1062930883168043028) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 1135012667535679552) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744825) (lf 7527172396562072010796) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 17181925424) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 3162467) (lf 1098968476816900132) (lf 9346855575561)) (node (lf 61026184060967) (lf 7379472327789397770256) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012103) (lf 7822284277342989189172) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8559955857719852957704) (lf 1941613) (lf 1941613))) (node (node (lf 819738705199775878) (lf 79170609111056) (lf 882806686598234160) (lf 819738705199775878)) (node (lf 103916265447589) (lf 7084306412609045069848) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158293) (lf 918844280381472840) (lf 64327135158293) (lf 64327135158293)) (node (lf 134705544077493) (lf 1153049057083326472) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 8781713105571002810380) (lf 4630585349)) (node (lf 125906229469349) (lf 1135002771931029550) (lf 8707836089169320017990) (lf 125906229469349)) (node (lf 1414164371881738282) (lf 810740297675210792) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728715) (lf 1130534358286712852) (lf 1728715) (lf 1728715))) (node (node (lf 110512261243017) (lf 3473729) (lf 8707754996888236507156) (lf 110512261243017)) (node (lf 128105521160357) (lf 1135019269370642508) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728707) (lf 6715425586424339398702) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1130538759554515012) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3211631) (lf 8560262117887677497380) (lf 1543675923)) (node (lf 1071952929991475342) (lf 6715425569931664982032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5302231115) (lf 1008905279020646452) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 9002749773083725561864) (lf 16980484301) (lf 16980484301))) (node (node (lf 48929945329673) (lf 864780748853870616) (lf 1098987168514752560) (lf 48929945329673)) (node (lf 65424767508503) (lf 6641611576436974796824) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 954875276960628812) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577872054) (lf 1152999579327774732) (lf 16577872054) (lf 16577872054)))) (node (node (node (lf 13221798021) (lf 3211553) (lf 9076626824669780443150) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 864791194952532022) (lf 9076843038133824847960) (lf 88859811120685952419553314)) (node (lf 8389140541) (lf 8265042157312772997160) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1130494776941264932) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167521805) (lf 3490121) (lf 7969732112650693017622) (lf 5167521805)) (node (lf 15772000427) (lf 138546787303491) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 864786791201767470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1130534363923857512) (lf 7047274535) (lf 7047274535))) (node (node (lf 3556941829) (lf 3416479) (lf 1044926379994775590) (lf 3556941829)) (node (lf 11215841098488869093392) (lf 9297978747454954586128) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832738445) (lf 918834384776822838) (lf 14832738445) (lf 14832738445)) (node (lf 1958125) (lf 972852292208689160) (lf 1958125) (lf 1958125))) (node (node (lf 119309428007049) (lf 1135014318682636312) (lf 140753461166128) (lf 119309428007049)) (node (lf 135801968418983) (lf 7379517368183718068248) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 1130493675550572552) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862694456) (lf 8707601870102859120652) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 1153052356020912142) (lf 13355786375)) (node (lf 1384489) (lf 900827140743299136) (lf 1153052362329145452) (lf 1384489)) (node (lf 4362592303) (lf 7379508371979579588652) (lf 4362592303) (lf 4362592303)) (node (lf 15101321433) (lf 1130522264866586662) (lf 15101321433) (lf 15101321433))) (node (node (lf 918828891648401540) (lf 3473751) (lf 1153056754604359702) (lf 918828891648401540)) (node (lf 95119232770189) (lf 8264825971336519286800) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 1008901980485697582) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 6124949611188743929864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087250813060) (lf 878294295977984016) (lf 7969885243834116915238) (lf 954862087250813060)) (node (lf 31339638579237) (lf 918813494592765968) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843401) (lf 7822320312737077985344) (lf 1843401) (lf 1843401)) (node (lf 16309182643) (lf 9076680864566774104072) (lf 16309182643) (lf 16309182643))) (node (node (lf 14899724430) (lf 954855490918711336) (lf 1153040264211398712) (lf 14899724430)) (node (lf 3825655849) (lf 9298059816646293913624) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 1130494775330652172) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513899808129212) (lf 1062926485121531916) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 9002902897670079692812) (lf 1335431)) (node (lf 1466531) (lf 1008913530458210348) (lf 9002983993249698086980) (lf 1466531)) (node (lf 106115288703129) (lf 774711500656181288) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627771322520) (lf 1130538755930636302) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 79791760605869320014209028) (lf 3424567) (lf 7305739396888977145876) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 109962102227016) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620231151800) (lf 8265042159511796252716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130531062167699512) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854089) (lf 3309923) (lf 8560118002699601379364) (lf 26939175854089)) (node (lf 61026049777679) (lf 774698306516647952) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 7822320306140008218676) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 675614714117668872) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31337759301653) (lf 1008913528579162128) (lf 1098979471933243440) (lf 31337759301653)) (node (lf 134702591025317) (lf 8264898033328603856920) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 1008916274136858696) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1153052355618258952) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 1153056753933271052) (lf 2483200005)) (node (lf 125905692565637) (lf 878307492533633076) (lf 1153040265150922822) (lf 125905692565637)) (node (lf 2056381) (lf 7379517376979811090472) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793297612932) (lf 3195205) (lf 8707908119275567382548) (lf 7379454317793297612932)) (node (lf 1044936279962468516) (lf 123151745400899) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 97926681115943860034904130) (lf 810743596210094126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3482023) (lf 1153040262869221412) (lf 12013707411)) (node (lf 26941189365801) (lf 810727102998806544) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758980235) (lf 7527136373262611120182) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 6789149491433807593480) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5973155865) (lf 900827138058944536) (lf 1062968266563715120) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 783709903281045528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 116554004594766) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913385) (lf 8707529812508821061644) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 8560172033800502018062) (lf 1543577607)) (node (lf 100617059377319) (lf 900819985864613942) (lf 1153051261475323992) (lf 100617059377319)) (node (lf 499757) (lf 1008898681950814248) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 1130512369127571492) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743115) (lf 3539277) (lf 1044917583901753366) (lf 95117487743115)) (node (lf 1417261) (lf 1135030264486920288) (lf 1417261) (lf 1417261)) (node (lf 47833655336967) (lf 9298023799943902789678) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798631) (lf 1130534364192292972) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190675) (lf 3539325) (lf 140748628820006) (lf 99516071190675)) (node (lf 3691421747) (lf 7822284257551779889168) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556295) (lf 9298077847537477845046) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248919785) (lf 1107960283043069960) (lf 17248919785) (lf 17248919785))) (node (node (lf 972878684850667656) (lf 878297596123529256) (lf 7305793459875714990136) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 9297978751853001097240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1130511267736879112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056435) (lf 747674507178983436) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208417415) (lf 3408175) (lf 738671705970737172) (lf 11208417415)) (node (lf 57727112241189) (lf 107215269249088) (lf 9076897093423981297774) (lf 57727112241189)) (node (lf 516143) (lf 8264952087519248678956) (lf 516143) (lf 516143)) (node (lf 17248821469) (lf 1130537658029604902) (lf 17248821469) (lf 17248821469))) (node (node (lf 9961593089371192508422) (lf 3359067) (lf 8560036937906308562980) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 7084306408210998558736) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1008901980485763118) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 7305541231908302716936) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47832446984211) (lf 878300893047848976) (lf 8707836071577133973542) (lf 47832446984211)) (node (lf 31339638464533) (lf 79170609201168) (lf 31339638464533) (lf 31339638464533)) (node (lf 123158994157712) (lf 918839882334961728) (lf 123158994157712) (lf 123158994157712)) (node (lf 7852679221) (lf 8707754990291166740488) (lf 7852679221) (lf 7852679221))) (node (node (lf 794649) (lf 1008898686447255592) (lf 9003074058645175894072) (lf 794649)) (node (lf 4362543157) (lf 8265060162915189489688) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1130512367516958732) (lf 5973385289) (lf 5973385289)) (node (lf 210014640521278) (lf 140746883989516) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 8707836057283482812428) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 864786796906020910) (lf 9076843027138708570180) (lf 88253503491431971867082756)) (node (lf 864792845495992472) (lf 7379481348182792060968) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1558297154291384394) (lf 1130494775867523092) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 110511187370119) (lf 3359035) (lf 9076626827968315326484) (lf 110511187370119)) (node (lf 89464347826477860678565896) (lf 1008916280780783688) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1597507) (lf 954857684640317484) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130538758749208632) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3228009) (lf 7305793448880598712356) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 6715398548333900709904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906181) (lf 918833285265195060) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788191944845590572) (lf 1153003977105915912) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5972893719) (lf 1135014318145765392) (lf 972885277557686320) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 7084324427007554584600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 9298113886230101524552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974951) (lf 6051171644292049518604) (lf 974951) (lf 974951)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 1153012773601722382) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 954862087988478004) (lf 9076861042636729712710) (lf 8412526037914533249156)) (node (lf 1466539) (lf 7527136365566029725736) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 1130512368188047382) (lf 794717) (lf 794717))) (node (node (lf 1006739467) (lf 3342661) (lf 9076861015148939018260) (lf 1006739467)) (node (lf 1044936279962452104) (lf 116561319477332) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 97926681115943859833552900) (lf 7379517380278345973806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161436819) (lf 3424633) (lf 9003074047650059616292) (lf 14161436819)) (node (lf 26941189333009) (lf 9297969740255699828752) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928551661581) (lf 8265006136212335362102) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960527) (lf 8560036922513145774088) (lf 7449960527) (lf 7449960527))) (node (node (lf 101715094462613) (lf 89620398915608) (lf 140751984590896) (lf 101715094462613)) (node (lf 93696104730988573316399126) (lf 6715425574329711493144) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 1008922871206690900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986815033) (lf 675616913140924428) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 9076689875064563744782) (lf 2617368583)) (node (lf 127005875314855) (lf 107214598225974) (lf 1153056759033544792) (lf 127005875314855)) (node (lf 12953559213) (lf 1134999473396301864) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1130534359360454692) (lf 794719) (lf 794719))) (node (node (lf 112709673787525) (lf 3539279) (lf 7969885235038023893014) (lf 112709673787525)) (node (lf 26941055082509) (lf 6641512492847125954576) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 8265042160611307880494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235077) (lf 3441023) (lf 8707691956389057855526) (lf 117108257235077)) (node (lf 12282405043) (lf 7527172381168909221904) (lf 12282405043) (lf 12282405043)) (node (lf 12322848423038629232654) (lf 954863182332723254) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140753462198504) (lf 8560117987306438590472) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 499725) (lf 864783498371137576) (lf 1153029269094957112) (lf 499725)) (node (lf 1515577) (lf 7822284261949826400280) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1130533257969762312) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711436585662906428) (lf 8560036924712169029644) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 22541129293831) (lf 3211569) (lf 9002749779680795328532) (lf 22541129293831)) (node (lf 31338833174537) (lf 105564055715904) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292335) (lf 819749695953223724) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 138001863180336) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96216999387275) (lf 3490139) (lf 1153012775078117412) (lf 96216999387275)) (node (lf 1062952877763674252) (lf 7822176171160722800656) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57730333745161) (lf 7379517383576880857140) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 9002641686692668473352) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84023517546404981246148614) (lf 864780748316999696) (lf 1153040263003439142) (lf 84023517546404981246148614)) (node (lf 93089501971846011145191444) (lf 8265096187314162008080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151123) (lf 105558888267840) (lf 5839151123) (lf 5839151123)) (node (lf 7852564533) (lf 8707836055084459556872) (lf 7852564533) (lf 7852564533))) (node (node (lf 4362280977) (lf 1135014319756378152) (lf 1153052358839484472) (lf 4362280977)) (node (lf 35737953443865) (lf 1008889885857792024) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 1130534357749841932) (lf 6510288921) (lf 6510288921)) (node (lf 17249050817) (lf 9002839847275296391180) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 8560172032700990390284) (lf 1106053)) (node (lf 303139) (lf 864785697394393132) (lf 8560181070686570725444) (lf 303139)) (node (lf 106115288719541) (lf 1008889885857857560) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307448473) (lf 137998239137806) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 40134926016521) (lf 3375413) (lf 828743699055116308) (lf 40134926016521)) (node (lf 57727649128485) (lf 1008911876090257472) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362575921) (lf 7822284272944942678060) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 138004682096688) (lf 1876131) (lf 1876131))) (node (node (lf 11745222791) (lf 3440993) (lf 1044925280483147812) (lf 11745222791)) (node (lf 26941189349391) (lf 6641602564839673528336) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147973) (lf 7379562419573154644020) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 666607514862911496) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834823) (lf 900827137522073616) (lf 1153052357631524902) (lf 100615582834823)) (node (lf 101716973740197) (lf 6346436649659320827928) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1008911876090413120) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 8781695088973470040072) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 872488965) (lf 3326217) (lf 9003056020057410568204) (lf 872488965)) (node (lf 95119098552453) (lf 1008901980485607470) (lf 9076897070334237114436) (lf 95119098552453)) (node (lf 516147) (lf 7379508369780556333096) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1130522263658627092) (lf 1827027) (lf 1827027))) (node (node (lf 92919001391241) (lf 3350935) (lf 9076680871163843870740) (lf 92919001391241)) (node (lf 128105521160359) (lf 1008918477656555596) (lf 128105521160359) (lf 128105521160359)) (node (lf 1614019) (lf 1008900880974135340) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731940489) (lf 3309933) (lf 8707755005684329529380) (lf 9731940489)) (node (lf 131403384938639) (lf 783705505771405328) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638012041) (lf 1135006070466002996) (lf 15638012041) (lf 15638012041)) (node (lf 130307900154029) (lf 7969732104954111623176) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410069) (lf 878297595049787416) (lf 972886377069330480) (lf 3825410069)) (node (lf 1499191) (lf 774702704563159064) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 112155958034508) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 8707502790911056789516) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 1062927584633159694) (lf 13221601413)) (node (lf 56628540153895) (lf 1008913530995081268) (lf 8707908156658962727000) (lf 56628540153895)) (node (lf 4362575925) (lf 900812289685913640) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 1130537656955863062) (lf 761933) (lf 761933))) (node (node (lf 909820592747806859) (lf 3293511) (lf 1153056754470141972) (lf 909820592747806859)) (node (lf 7181033515) (lf 1135023667417153620) (lf 7181033515) (lf 7181033515)) (node (lf 7822338331541218279556) (lf 9297978763947629002798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130538760896692312) (lf 1892455) (lf 1892455))) (node (node (lf 3556974613) (lf 3219847) (lf 828753594659766310) (lf 3556974613)) (node (lf 35737416572945) (lf 7822239221555506102288) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832738501) (lf 900819986804178998) (lf 14832738501) (lf 14832738501)) (node (lf 131407344877742) (lf 828737101985349640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 1099008059235991600) (lf 101715094446217)) (node (lf 135802102669479) (lf 8264952076524132401176) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1130481580922486792) (lf 65426915254295) (lf 65426915254295)) (node (lf 7047159865) (lf 7231862344203410636812) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9076770939857856561166) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 1135007172595253302) (lf 1153055660595642472) (lf 8486285992611741450374)) (node (lf 1135012671898681516) (lf 783720898934194220) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843297) (lf 1130504672680280102) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 9076843001849941131286) (lf 7527046280383705464964)) (node (lf 90673421238059478307651620) (lf 684626313432203280) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126457193447558) (lf 9298077843139431333934) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781959) (lf 140754334695542) (lf 16577781959) (lf 16577781959))) (node (node (lf 954862087250813074) (lf 734170311808974864) (lf 7969876236634862157862) (lf 954862087250813074)) (node (lf 16308920467) (lf 9298059812248247402512) (lf 16308920467) (lf 16308920467)) (node (lf 1843405) (lf 9298167919530025418806) (lf 1843405) (lf 1843405)) (node (lf 16443662515) (lf 7969876220142187741192) (lf 16443662515) (lf 16443662515))) (node (node (lf 12751913102) (lf 918841537642201128) (lf 8560262128882793775160) (lf 12751913102)) (node (lf 35737953558569) (lf 7822320290746845429784) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348761) (lf 1130484879725854732) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345131228) (lf 891789696731316236) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 7969885229540465754124) (lf 1597573)) (node (lf 1351843) (lf 94568939372588) (lf 8560262135479863541828) (lf 1351843)) (node (lf 106115288719513) (lf 6641602578033813061672) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866671256) (lf 1130522263255973902) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 79791760605864921497911300) (lf 3522869) (lf 1098959680723877908) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 1135014321366990912) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728441) (lf 900814488709169196) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 1130511270958104632) (lf 1892515) (lf 1892515))) (node (node (lf 1140973581) (lf 3195235) (lf 1107975676205858852) (lf 1140973581)) (node (lf 34637904994319) (lf 7527046280379342618640) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490512009) (lf 864790090273521716) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478797) (lf 8707529810309797806088) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1253401) (lf 107212048089104) (lf 1044936275599491120) (lf 1253401)) (node (lf 103916265447573) (lf 7379454317788934766616) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 8265060189303468556360) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 9003074032256896827400) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 9076861010750892507148) (lf 1409392645)) (node (lf 125905424130181) (lf 819754099167117364) (lf 8781623065464292442182) (lf 125905424130181)) (node (lf 1564861) (lf 8264952085320225423400) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1130537656821645332) (lf 2056403) (lf 2056403))) (node (node (lf 6198790635083801870468) (lf 3522881) (lf 8560262109091584475156) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 10939449422) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 7084360467899201519662) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 140754334285892) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422740499) (lf 3244399) (lf 8707836070477622345764) (lf 3422740499)) (node (lf 1071961176664260750) (lf 7084360451406527102992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5167996939) (lf 1135006070466068532) (lf 5167996939) (lf 5167996939)) (node (lf 16980484269) (lf 9076536749378697986056) (lf 16980484269) (lf 16980484269))) (node (node (lf 48932092846101) (lf 864774695835664408) (lf 1107994367903711280) (lf 48932092846101)) (node (lf 65424633258023) (lf 6715398552731947221016) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 8265096220299510841420) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805928259766) (lf 6051198665889813790732) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 7231862348606289805445) (lf 3244321) (lf 1153022669206519822) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 864791188510081078) (lf 1153049062452035672) (lf 88859811084653856798556166)) (node (lf 4094074925) (lf 9298059825442386935848) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 137999715532836) (lf 16980386013) (lf 16980386013))) (node (node (lf 42334217707533) (lf 3391821) (lf 9076536757075279380502) (lf 42334217707533)) (node (lf 11745452171) (lf 1135030259721961507) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130537662458789992) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704425477) (lf 3441021) (lf 1062940778772693030) (lf 5704425477)) (node (lf 11215908654132681310224) (lf 7379562399781945344016) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15906480269) (lf 7822338321638029361206) (lf 15906480269) (lf 15906480269)) (node (lf 17248936169) (lf 1044909887320358920) (lf 17248936169) (lf 17248936169))) (node (node (lf 828746454143238280) (lf 774711505823563816) (lf 1108019656671526960) (lf 828746454143238280)) (node (lf 135801968320663) (lf 7527091320773662916632) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1130494775062216712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338057388088) (lf 9002749775282748817420) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 1153056754067488782) (lf 10134610055)) (node (lf 26940786663461) (lf 918839888039215168) (lf 9076897092324469669996) (lf 26940786663461)) (node (lf 532543) (lf 7527082324569524437036) (lf 532543) (lf 532543)) (node (lf 17248821471) (lf 1130531060959739942) (lf 17248821471) (lf 17248821471))) (node (node (lf 1171471) (lf 3490135) (lf 747687701318516772) (lf 1171471)) (node (lf 130303739125925) (lf 9297843639466133225488) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 954858784286212142) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 630578717843881992) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 774708755769425936) (lf 8560181054193896308774) (lf 1237015)) (node (lf 31339638579221) (lf 8265060158517142978576) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101141137) (lf 900825484362317888) (lf 15101141137) (lf 15101141137)) (node (lf 9224480056519836713138) (lf 1153029265873731592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 122058542596238) (lf 954870334661230632) (lf 9003056044246666379320) (lf 122058542596238)) (node (lf 3825655833) (lf 918817892102406168) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 137998104920076) (lf 53332287332425) (lf 53332287332425)) (node (lf 9335178535360133824700) (lf 1071933684510490636) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 9076689873965052117004) (lf 1597575)) (node (lf 1351717) (lf 1135001675037114412) (lf 9076770969544670511172) (lf 1351717)) (node (lf 101716973658265) (lf 8264916056523206393896) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 140754333843470) (lf 761939) (lf 761939))) (node (node (lf 84122371432583) (lf 3473719) (lf 8560117993903508357140) (lf 84122371432583)) (node (lf 89462576903014139050622984) (lf 109956934729795) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140750441922748) (lf 7822338316140471222316) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 1130533261190987832) (lf 1990851) (lf 1990851))) (node (node (lf 3288473615) (lf 3342691) (lf 8707691955289546227748) (lf 3288473615)) (node (lf 91276186993368266130636814) (lf 8264916043329066860560) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14564270277) (lf 900818887292551220) (lf 14564270277) (lf 14564270277)) (node (lf 59930162339885) (lf 7305586267904576503816) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 48929945346069) (lf 1134986279256350736) (lf 1107986671322202160) (lf 48929945346069)) (node (lf 134702591025301) (lf 6420241640352802766872) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 1135017065582280776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041811574325428) (lf 9076897037348888281096) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 738668407435853838) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 900818892459933748) (lf 8707908146763358076998) (lf 6641602578041397330052)) (node (lf 1564851) (lf 819747496929968168) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 137998776008726) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793767399558) (lf 3227973) (lf 9003056024455457079316) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 123158389325902) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926090784102505085681668) (lf 8264952088618760306734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3252619) (lf 9003056033251550101540) (lf 14161191059)) (node (lf 35737416622125) (lf 7822230214356251344912) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772246155) (lf 864791189248278582) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 7231871349203642138632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48932092846089) (lf 918841536568459288) (lf 1071975465952673840) (lf 48932092846089)) (node (lf 93696104730989123407855638) (lf 783709903817916440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 1135023662652096590) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913369) (lf 9002677717688710758412) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 9076680867865308987406) (lf 2617319431)) (node (lf 96218610196615) (lf 900827140072210486) (lf 9076870059731589120088) (lf 96218610196615)) (node (lf 8389107757) (lf 954855485751328808) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1130522264732368932) (lf 1826911) (lf 1826911))) (node (node (lf 112709673787531) (lf 3359055) (lf 1098960780235505686) (lf 112709673787531)) (node (lf 26941055131685) (lf 6198790635077291409424) (lf 26941055131685) (lf 26941055131685)) (node (lf 56630687948871) (lf 900815588220796974) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1130537662727225452) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235091) (lf 3359103) (lf 7231952430489609371686) (lf 117108257235091)) (node (lf 7717953587) (lf 864770299064221712) (lf 7717953587) (lf 7717953587)) (node (lf 61029271330887) (lf 100061330128950) (lf 61029271330887) (lf 61029271330887)) (node (lf 1941737) (lf 140746615554056) (lf 1941737) (lf 1941737))) (node (node (lf 972878684850651272) (lf 810740302842593320) (lf 7969876246530466807864) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 7379562404179991855128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1130512367248523272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056427) (lf 7231871351402665394188) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 6789140490831622602772) (lf 13355901063)) (node (lf 31339370061863) (lf 954868685058244672) (lf 1153055660998295662) (lf 31339370061863)) (node (lf 12953575607) (lf 7084369473998944649260) (lf 12953575607) (lf 12953575607)) (node (lf 17248821465) (lf 1130538757541249062) (lf 17248821465) (lf 17248821465))) (node (node (lf 81605370723237347941498886) (lf 3391835) (lf 8707610890496253411364) (lf 81605370723237347941498886)) (node (lf 846771849111306380) (lf 7379454313390888255504) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57730333745221) (lf 1135002771931185198) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257833) (lf 7969624018563054534664) (lf 15638257833) (lf 15638257833))) (node (node (lf 47832446984199) (lf 819744752043212816) (lf 8781623047872106397734) (lf 47832446984199)) (node (lf 64325255864357) (lf 1008885487811280912) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 918839882871832640) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 9076689871766028861448) (lf 8389566565) (lf 8389566565))) (node (node (lf 532497) (lf 1008898681950724136) (lf 9076861034940148318264) (lf 532497)) (node (lf 31339638497305) (lf 9298077831044803428376) (lf 31339638497305) (lf 31339638497305)) (node (lf 48933972287513) (lf 1130522263121756172) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014103650366) (lf 7305739392490930634764) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 1335443) (lf 3178761) (lf 8781623033578455236620) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 900815593925050414) (lf 1153049061109858372) (lf 88255274414894044227608610)) (node (lf 833265998702641304) (lf 783718699910938664) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 137998641790996) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3391803) (lf 1153022669609173012) (lf 84122371432581)) (node (lf 101716168335525) (lf 1135017065582231619) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 94563771990060) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 140754334187576) (lf 7315726437) (lf 7315726437))) (node (node (lf 3288473609) (lf 3309929) (lf 7969876235535350530084) (lf 3288473609)) (node (lf 91277957943850287122137102) (lf 7084333429808762830864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502109321) (lf 918833285802065972) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429720636300764741676) (lf 6125057697579801018376) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759301641) (lf 756694357796782104) (lf 1044942872669356080) (lf 31337759301641)) (node (lf 9002857885867424759956) (lf 7379472332187444281368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 1008916274136924232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974935) (lf 6124958620587021942796) (lf 974935) (lf 974935)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 882783596853985294) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 1153051260267364422) (lf 8412526040113556504708)) (node (lf 2056371) (lf 864783492666884136) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1130522263792844822) (lf 6241820749) (lf 6241820749))) (node (node (lf 9814001136676590682123) (lf 3162439) (lf 1153051256911921172) (lf 9814001136676590682123)) (node (lf 1400875) (lf 1008922875703066708) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 7527091332868290822190) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1130531064315183192) (lf 16443547845) (lf 16443547845))) (node (node (lf 945853788350218387) (lf 3449251) (lf 9076861023945032040484) (lf 945853788350218387)) (node (lf 35737416622097) (lf 7084369458605781860368) (lf 35737416622097) (lf 35737416622097)) (node (lf 12249124504285601153092) (lf 9298023804341949300790) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449731119) (lf 8707610875103090622472) (lf 7449731119) (lf 7449731119))) (node (node (lf 119307280507029) (lf 83568655622168) (lf 1062977062656868400) (lf 119307280507029)) (node (lf 101717107957927) (lf 7084360455804573614104) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 1135023662652112980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986683961) (lf 9076473701182937939980) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 1153030365788028942) (lf 4764852231)) (node (lf 100617059360903) (lf 1008906378532012067) (lf 9076861061328427384936) (lf 100617059360903)) (node (lf 16980123837) (lf 9298167911833444024360) (lf 16980123837) (lf 16980123837)) (node (lf 6376054863) (lf 1130537657895387172) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552868493) (lf 3375445) (lf 8560181045397803286550) (lf 112711552868493)) (node (lf 59926672416805) (lf 6715299469142098378768) (lf 59926672416805) (lf 59926672416805)) (node (lf 126457260597442) (lf 9298059828740921819182) (lf 126457260597442) (lf 126457260597442)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136316053) (lf 3473791) (lf 9002839861568947552294) (lf 117110136316053)) (node (lf 12148170899) (lf 900799095546380304) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879339945998) (lf 8265096208204882935862) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913395) (lf 8707691939896383438856) (lf 7986913395) (lf 7986913395))) (node (node (lf 761869) (lf 878307491728326696) (lf 7969885253729721565240) (lf 761869)) (node (lf 35737953558581) (lf 864774697110732824) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 1130534357481406472) (lf 5973401685) (lf 5973401685)) (node (lf 1711436585126035516) (lf 8707610877302113878028) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 40133852209159) (lf 3244337) (lf 1153011674492731412) (lf 40133852209159)) (node (lf 57728185999399) (lf 105558888177728) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564855) (lf 8264961094718503436332) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 138001997414448) (lf 1892581) (lf 1892581))) (node (node (lf 9731956871) (lf 3539291) (lf 828752495148138532) (lf 9731956871)) (node (lf 8707709974640019669132) (lf 756683908007133200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101460469257547055112) (lf 7527091336166825705524) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449976939) (lf 9076428662987640897544) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893331) (lf 864770297789153296) (lf 9076843010646034153510) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 9298113855443775946768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 1008911876090347584) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 9002983960264349253640) (lf 7852433461) (lf 7852433461))) (node (node (lf 6509764625) (lf 783720904101576748) (lf 9076897063737167347768) (lf 6509764625)) (node (lf 4362543145) (lf 1134990677303214104) (lf 4362543145) (lf 4362543145)) (node (lf 5973286937) (lf 1130537656284774412) (lf 5973286937) (lf 5973286937)) (node (lf 141304224555201) (lf 9076626823570268815372) (lf 141304224555201) (lf 141304224555201)))))))
set_option maxRecDepth 524288 in
private def p41291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e32049c09300020252a07c3c704d1503624f802d0975502e0de932aa803129ca005409805a4fb2a03c2090daa0ecc12854058ec61ea2202c489080950060259400a807082436b8250a6731b7c99c54018a3a132a9ffc30b049d4ff646393f5049d4fee25086d30b8613729fcd2f511814fde1cb8168a7eb240443253f38dc21ecc9f8c6910e8d4fbe186824ea7db127c355858f09754fae03c930aa7d3164425d53578d7e16ac9ab5295894e4a529f3c3b3279905ee25084dd02f620f446253e58da6173426e4825920220929f1c1c327c301a405a53df8dce0f6603684e487af0f5c21b83d8a7bb00ec09093aca7b7016c0bd53d98d661bf29a3c207268d4f3610493cca7af0824185824f27ab03cc9e9c86127a324dc41a53cf841209f4127937701214f36366806104a1137e25484dea79705f4431883d926220f29e4c2b10a5202da1d2c07309c50e861d2843107414bce03c92f2a78f083c0228236a78b100c1ff8bbe8f2f04cc0b147938f2e1a0c3c953c38c8a033c3f6871905d24f064a8886f926a21ba6c2c77b0efe36129dfc2c106394ef6361823e8b4f169c31953bb8182038a9dcc7630f214ede3b186bf0f214ed621793b38cca07b2135c47f090209aa813c47d07a124864538920a043409c81087c32035409e3e387c5204d0886103803105c608829d8c13302d14ebe0608108a75b030407353ab8266030401153a98fa6200a3d8d2bf08861dac1b447ad8f5a1a2c3d852afa55e18ca9d3c2110dd209aa9d2c47926054e8e21c82f8a743129c325864d09994e7e0ff89aca73b10cc21c8496a737258c452c42d116222929ccc3b7272f257444ac93f11294e5617c83010596039224dc1f909354e4e06080e48edf15fc3b7539184260b2c011536d80b24db29c7d2830832058a9c6c3ab04a14e2e1858b1ea71311e42485387802a1a6a9c2c6d72707128426d5381a7021f0c3e091eaa70347fc3e3925aa6ff128403284dca6fb1ee43db91e6a6f70844372869aa6f308240cc83b3011609449bbd291103d04ee09d8584a6eb4dd459e8779166d4dd63bd877f16fd4dce047885390a6251c410487f926e21fa9b8c6f5049e4dbe948891890f7251443d536d8942136c9b5c08f26d322fc4a2881e92af255c4ac88dea6cf09ec1498f42a6cb1ed4745536385920ca29b0ce9b06ea38ba9afc45d26494d763bc8c2aa6b7165c9acc94f11c724fc4715357894e147c02084ca8ed31a6c3ea87690c654d56236848a927b253c3e68815902a24f29a9c49f09714d464a288bea69f081c110534da53e2d3a9a5c06901614d2656b840115e91d963ea87650c654d1e1ba86a5006a088a9a2c78b0fd54d0e099816481db14b431c854081d303a400480eca52f11fc94b47838f0e1e0c34d53418f3e1fc23f6c4570e321f7a24dc1f103ee2f820b6c6550fd9059e0b3800b02d91266107803f0d820e54155823c8173126c2178498816f02e400380b69017012c2634809800a202c404533f8e0e14e2273c07709cd4cf69428902907f24fc41f44e789521b9c273533b8d6a131299cc211078a0a9c13453378d4a088298bc4a9262d4cd61e7931ca6671b9c998c76307921eba997c365088545668ac87bb22c14cb63e387bd22f54cae099818c913724c444d44e189521382994c4a7041e013401153278a0e4c62992c2c905ed20de4a388369257251449553239c2618ca990c6c3009a132245dc90111754c7e4a38852a63b1d8c3d744e18a16138298dc50d26331b7498953178a16139242dc13300920e640b448139026216a98ac4a909c14c4e25484e2a6231b8c375832aa61712a4985530f844e008a986c433065d4a3e39d832e91b74a3c46d530b8dd6138a984c6e904d14c1e108826aa60b055c0ae8022a6070b2419753018ca216da97fc4a909cd4bf625486eb09cd20b649b882ca5f7117c24b48d792b2235a41cc9311071249649b8924a5f31d8c3c7488f8e5a1cc4655481b9036223a97bc7d30fd94bd64a388b4a5e71bac13448e792b2239a978c8431209205e40b88da90db253443652ef92962412976c8e712b22522477c90b11dd4bae40a88eaa5d322ec4808858a5cf19542a952e588ba4af2479c8b5128e23ca971c88b127e2112970c8b5128e246a96fc46f08ea332296ec77b08a61f7296dc88b127e253a96cc95712b2221a96bc2c906551cd6164873504520be296ac67f0f554b4e40c8952a5a31b843d552cf82c2130c2df529d87ca4a72966c66125971fd4964d28512914b1e4ad894b25714b1622e8490a573114495c52c388321242960c41525014afe109821508854af616482fca5771f4c23287370fdd207640e8891076d4ae6324877b0fb94ade235929c9087253442152b5a542122a959c22508c20bda958c10703d94abe09d81ea9113253444452ad895612b431952ab86aa0e02954c5df0af2166a953c5790ba54a961ae92a38592118422152a1929622aa94fc1f303ee2b8a94ec355076d4a6e32487dca533057c0eb5297830a07aa94ac6bf09954a4e4289291928a2172486c963091622be40d88ae90f3206c43c4807900e243433e528f926a257a946c7f725170c74944c95f10ef24d443b487392b221ca943c1330045252e4a6894aa50b25644ab528388264a0622d8490a4ff118417c484992ae256445448199032212293ec0ad03ad) (ReplayFast.packedGroup 6 0x528632787e6a6df01849b7549f88f21252a4ec64b0b6d526e2fe85e515d5526629d84b4a92f056409f48b58ec622d2a4ac6ab28cd524e2d684caa92344142e3910ea91f0c2c127548d8082522e35a84c8a68b0c2c9a254898db61bf2a43c1e708fe1204131548588f6079a867c5cd2265433686685c3219d520e2c893e4a84f1b6ca1354818b7a182aa3fc2a900d602caa3cc6db280951a61b1813ea66f4cdc88a90f104f643fa9fcd3f909b944a62e285c7225150ce26484c70d7e16e2a0bc66503d14ffe2d99294a7fb01b498a53e99caa18ca9f2d3cf0d4600dc48d92f528cd4f5e2f285fd17d14f4e02e830b0d9a093a9e7c6a30de94f0e9fa9402a6fb1aec2645379900202e29b8c47f27654d1607b93d3049d4d064648867049d4cde99b910704ee43d299bc27f052243ba996c6e504cd001641c8004a59f4ab4a3452b780aa4de20bdc06302f54ac602e93d6a2b3015c9e745938d9a164a4acc69f26e1253636793fc928b115c9e1493fa65a456249bc4a728f124d602b93fe92630194a0b491789424f9248ac0652865244e3da937c9223081c99b490b8fa64d12484c6612681240632892ce843f081c10f421d840e0872111c207044512d624f84b4896f127c25b44bd893e12f247fc3df256d094e10482528497082412544dd89421372127c209049d0936104824c91fb120495848b189ee4fa2425c8b110952216485888491a7242c48448cd9216234a453c90b11990d6e453835a9023229c4084881914e2202413c8a7104d203e480880e918f2404463482f920220ba468c93511a1232e49a88ca90d724d4435488b927e222a441c94d110520a64a68828919f2534467489f92b2227a05fc959017d22464ac8890901b24c4406484f926e213a402c945100919f648b867c91f7245433e48f7922619f247ac9110cf9187647f861c914323ec30e489f91ea1872442c8fd0c39220e47b861c885b22842164829913e10b21adc88506b52036441835a817f20a405f4005901a0012402c8050009203e407800490232044002547d8dc6137aa1ac05f28694f260e693c8a8070194a01541389e6504a1d2c4a907494ef610793bc8edf1f543b742218d52088209dc4ad02754e160329384a67f12ac99f416d8fa605b29a3c28b268d202e253880aa8f711e496244e180ee138299dc4a726754c5e03b931684cf084413342658422099229cc4ab0a7108fe107823e847b083c11e4239841e08e211dc20f0475098e1088262898f129c26344cd894e1332385c7d70e151fae3e987ea8fd31f4c3f447e78fa61f9a1b4c21506d116162568584846f083c11b47ef8fa61fba94dc4592535132625384c8898b129c262530980ea4c22272c6e709c94ce603a9338a643129c99052bb8caa4aeaa3cc54b099151660bf8022a7ef0a94a2c430182664fda17dc2fb08660c02451c61d085a228c47e53e9806e4fa2a3bc01901c5164e13d8592a8eb144ca39c06d28e31b8c98953df8a2612a49ef54158d765052952c47d254951be43f834e9147242c451438f891e0e3aa0fc06b054a503a433c8a710cd4dc614886f4a6df09fca0f4947874e063245fc3bf088522d637087a88b27082418693708b174dbc37a44db8082147c9f144bb831a006408444b9806e128448d8919128e251445a88bf097212ec26e84db0b26162c32f852d11d7187447585d2a61308441e7930884d7084413581e6a8db20ec48c540f8422503a470c94d11c14fa624f86a327d15176250945ca8d71ba41e3931ca8d31d9409d86328b6301e497e45a78b62169aa33c49f097509461048250a83f0824366941ea8cb118c221546387921eb29fec209286a0c549fe5461821a023aa2cc21128b1517e01481ad012151762e284dca7df08249f7545b8b5a072c30852f384220f1c97948f98c3a23ae475893f11f151661e292f2a8af01cc97f54558d461b2437a54538236023a9c6c7630d7e4e32a07c6e9281d514637487a89243209c49086f482fb04b40cb817ca87f071ca1f544fa6ee022aa26c8670cfa229c48b451180ee1442a25c199011516962d2863289cb12a403b84e4a89319442dc43d989520f62491c947124520c64a28830925f24dc497544785c21a9c29e871ea88b069404553cb80b2064c09693caa88721741a653cb876617349e5940290f7082443d5441839250fe01e80b4a87b16ac30849338e82219c4538932a8031ad4a004003800605e2a1dc489069d50062d69400913b256444e842ca8530674a145439825a065c2c8803702a54ffe104827927fd50de08f8092a86b1b3c2ac9382a8670ea4a015431839250be01e80b0a85b14ec9c944e389521b7428a84e2a857084497945bf837602d22ddc5bb0c4216faa0ec0652839230e22e82f6906b20d4461542980be12842e284dd02f6230c0018835926e20d407944cb894e132a9e8c0f727a2230a43dc24f069e217643d885ca84f1bf434187a8a84b11dc1e884310921508e36f82a928231484a08483b928a20eaa10c3c90319507e1d48250a82b129c0239414871f0e3c211541da7f64fd404ac20901291c7e37f871ea837030408581088a231b74254851109c90f061e08442a8330c0c084541789420ecc9f2940327eb4fd446354158aa21322a09c05927f5243e4a3890f0cf909a61088268a8231ad437e538d8b660e5c3ca40958daa)) (q (ReplayFast.packedGroup 6 0xc040128041007a00ec91090bd205e13ac2c882dd25d10c069298175219e48f4a6b830124be01a44a384e909d602c491081bb0d6a42f449b81d9205d251e9298175219e48f4a6b830124be44fca1680692392251c33d869d0d5e1ab4910926f0a4253449ff947f217a460c01a806529be08744289291291e41ac0ec9419018240baa6fc2dd29bd251e180925f227e50b403494f92a02251c9108133007242f4a7f88bd1026088ca67837529de02baa7cc30124be44fca1691c906d653e40dd90bd006a088c4288859252222ec93994ff2442508c3a7918324d6019436b93eea9ff1644a3354f980d2149c0584947a85a01a4a7f885f2a02488401c94f9117a204c11194cf015e0aa48c189472805533e0dd81c1299d54068e485210d6a5344598811d29bd53fea16806925ea4c7ca7c92210a4253440588223037600d485e54f98072519c2c38591217a06ec0b454d180d21484a6880b1056206eca67d1f706ea42f2180d13f299e0c04a6454cfa3920094020803d0076488485e902f0b220b74a674301838213c4365942d00d202c43e0926f0602146c9104301a9f2161c2c88301217953e601c86a528ce53de97a94dd92361bd2a6bc17524a600fca6b925f0f8e47dc15594e2a9af00fc0ba8069055e149c059542d80d2472476c826d27b644fc01f94e323ee0a4413b94f6a7b70a1c137828324be460c99c91f6a19f05d403492532392433c0128041007e00f401d9221227e42f4817859105ba50b416e93db299f0a1c27b92e8a85b4724274851525d20a1c92f53dba632497a867c17524a6143c03480b1038247dc86794cea683017418586cd10f5433e034931882eb05d491e817b8a1e4ff20bad0eb02f641ac0ba902f0076494ca169341230601aca3f80b3219e497a9a0c5c500b600ec8e4830b0dae4d0492f94d7118a232441e8867291e52a413691f7016e063c0e393db2179535e2e284dd09d6528e91086b5126d4d0636b84f104f64d0426e542da1d61714835805b239213a4293925f0d9613744648867285a460c13d948ea85b149c92f806b290e433e15294c882f705d4817803b21d6494c8e48067219e02cc05784e9031e50b48c180610a1e48f42e286d709ba232443394a923ee071c85e812d02f550b60338175205e00ec86780b329f2019c86785a924d605d4817803b016613a487592531db2018c2e286cf09ba230446392f5123e528c92f852129e6488489f86af007250b49a954a380ce528c9e794e72441433e0ba902f21d6494ca6e90cf23060a9415494d6a19f13a4a7c806104da030403385c50dae13744648867219d537692990eb02ea40bca7e913f00ce00ec8e480b1031e53fc8fb82a50562071c8c1925f217a018436686a5025a537491e84f10b8a05eaa6ed5010b265372a80d4c7244224dc33f83a4a9ff1f1ca7dd25f10af1d6c93948358552460a0bad0eb24a620d4835817529f6215ca7ec2ab055e535a42bd38b29f609b403380c9239244fc17d803105ba2c34a639221008202c442b91f7038e53d242bc18f0082215c9ff87c524dd215e1ee913f217a04b41ba8b07043a0e8442b86bf1072132c2c38152a5d31abc9a792e928cd53ee03380c9239202cc020803f244244fc17d82dd298e535608e8b0ca98f13dc27594d524bd05d6a7c925321d605d49c585c515fe149c92f94a3a3920a4414394c6a71704748e44175906a41ac92991c9023a02b413684e900ce43ac8e4938b2306528c8fb82ab056244fc92f803105ba2444428817529f3143c91e54a387ba068c1d483d715bd4e2e06494fb239120d606490eb24a6472405e8111294613a4a7a8835271609b405694f9230653ee15282a123ee44fc17d81a305ba2b62a7cd1c925621b5c366923d0a2a497a9c5c03d271602ba41ac05b239201b4035923d2306171436b830b106a13729c5c0ef239202740e3948703ce47dc2449183090211ec9c554f7a4be53cc8c154f583b242f2a79c6df0d6e53c61348267047a4a9411d54e98d8608f2a51d1c9022253a492994a316c617b457154a3816e43ac9fe923d09e2528c92f94ef856247daa74d1c9022203bc92981d9217a071c8fb848929d153b622e849129d710e417e54e983ce505c23d8b4f16b2178c5ab54e78082146c05954e58d8608eaa71c069038202baa70c03f046d537e49b902ea9bb51c493554db806e127c09680052871536698f8222a9af532492f44e380da138aa6ad31b2479534e41c8856a9a3010429080b2a99f1f1c92f54cd87ba0f5c1d48c36a99719dc93954c98f8e47daa63d13f23ee1264a62c7c124dd530e3668281049d5306410881f263e4a44111934f049e09442278371058211c44148893076d517e02b828128bd52fe9489419280600644a341758dae019410484a125224d44a0c940309ba02ec0ba8804a8331b5c032932da522433ea0c824ea19b0c9c37293068b530c9c99645a5a19a171486745838b061dac09f41958b5216920bcc12d032a05e2a2ec06328b952f63749334a977103c24854b988ee124a216c86f08594f4602f943506224f42a51c5c5294552de2fe85e517f552d63748266a9670b4434d54b1827e008aa57c79f17f552b687f87bd221d52ae2d984cca2530e442478422a19744a486540f980b603e2a54c2771229529e23d8496a94b161c30753db825a4f6aa51c1a315d5) (q (ReplayFast.packedGroup 6 0x2e1e36f86b705462e1c875945d26152e1e36f80710546099c1819339287647da415d2e901a5144615393d881f30a8ca7940f78da24fba069d1c924d6016c7c8906b0622045407b91f701a64a4441894cf23064ce487580f90ab248f403c931a81a703dc8fb94d100b63e448e4811500a6213c935881f1056023c0458b87205e02f406990bd173e064c91e90eb0d9e156499c93452305034e5c3902f09d2016c7c880d3244213bc27c85112479034ea6886b500965324264913f0a760b740694b8789d2215c91e8b9f217a010ca518857247a016c7c884f90a23494c2888b86a9a3016c7c88025005600a489f90bd29930ab435b9327872608f207bc05b1f22472408a884f24d603dc81794c9004a00ac0168029227e488485e86b72802494c0db9327103e024c2748936a64f016c7c8929126a2533ca689183247a01e499354d190ae50d2a67c6d1126953161bb94c4a9934724935884f0622016c7c8811500a6533c411947590fe50ea07bc05b1f22472408a926b0622014c4278027017a533c40f883101ee1564a3a94c8a99f016c7c8808f011606dc0cf81ab24a643ac85e8511280248f42779220a993016c7c891c9022a014c427926b0ab2532491e90eb2632067c03c808b2306207c3689291126953262ac923d298f01dc98c52e98dba4ba2a62c6ad044514ce299870aa8ff0d741ea54758a1a48f2a37c06f283150b6a698152a85306cc92953f78122506440f485780b63e4442b84ef008e48829edc6b50a3a1bf29b4c3a918694d2e9bb824ea65b1adc37e530ba4a6148c37e52e98a1a0e925cfc05b1f22064c0d690eb0a22494a5c3c19921d5251e375826690af016c7c884e909de528a41dc0531075213e02d8f9123920a4ca7d483ba86a4da4046413180d602d202dc05b0a4a04c48fb81cd2996184a417c127016120160e1934a8263215c02d925f0f8649bc9ab9221100a48f42768130900b20bc8c1806b00b614949854131905e460c035925f24e6016c33b87c324de4d5c91091c9052220140988125107504c6835882f230601ac92f927300b619dc3e1926f26ae488409891c90522201441d810b09121d4c37a926b123a0c44a37483b80b6149409894310aea42f429d8037106b53dc9a9482fa4be49cc02d87c324de4d5c9108131239220bc91e84ed00ca164c3a9926a905f016c416c52527f9201602d885724be1b24365926b28ea48f2018c03105ba4d3a187c529007e0abc9f14207a65a21420bac06107520942098c05b0d461a84910935724dd03d6360823c80b703d4287813101ea01b402d913f007e05d411e81dd8cfe4c4a0bad1c901ea01b4103925f0262016c89f803f016a07740ba830f26261bac371918324d60c340938c1d0cf619fc11d467b88c24af2187c29104f647dc8c1840b2855081e27180f483bb03d427493fc8263016c89f82af24be494c15594c881eb03d4098923d00b644fc0ba925303ba13ac910856b2641077676c805b227e0c3c8c18207055e00fc35b823d08c204c40ba91c90cf641ac0338121016a0bf421c92c103ba47dc244827718750776817805b03ba44fa33dd23d1db2016c89f830f23061b5c10382af007e1adc11e8461026205d4085925323920c2c09392bd183a50a413b90eb23ee19a603481c101690c3e157803f00d653ca183c6b70475081e02d913f24a653f4103430188f24a0a103c05b227e00fc929823b0d6e1b04a62925e834753149294131a47a016c89f803f02ea494c27480ab015204c4093852724be068c11d86c12989068e3659221205e00cc02d913f007e494c0d1823d0d8249bc9f688b326a2517487581d90f2e42f20d1d02f00b644fc929846105fa10e40d181dd872653d20d1d1c923ee124414881b509122e32098c52101eb497c02d913f24a61f0493787c7093247da02dc175024a016a04cd31f29b9016e02d817502164724835809921d601a49ed8127205e00c416e8131247a068c92f891110a22154948887f27a60d448c1848901e9068e28d9318826341ac0ba8127205e02f48e482dd0062085c17d805b0a36026487593db00d20104085925300be04c492f948d0a76034c415882f252221649a7821d0cf6533ca478835016904c648886cb09e221446099351014e13742f68b9e81eb4fdc8fb409982de016c10b817524a64724093851b205e0bec16e819d03b242f404c80a7038e47dc1418489290a304204ccb9f282e2ea42f18ba680b7081c0ba92532392488418090eb013209b4143826f0506497c8c191f700d61b7c09281270a4e41ac817943f27b2016c05e90bd24de0deca6d400380b620c441d800301e50266910925302ea026404b94c72442494c07a90bd0b2205d401c91c925d20b74a1640f58132071c07a4099860243ac910821702ea494c8e48127205e0bec16e819d170e02ac04c8947173d03d618090eb244200e4357849f040e05d40859253239247dc0d18125024e41ac817805b017a0b74244934f10a221544188805105a213c07a80f3026204bc06982050a5a0c3c18381df03ba19a44514301a44205d4180942d824e40ba180d1c927b60c0403480390d5e494c16e934f10b222ec4a394ff28ce42f42c390cf83764d0a4a3d4c724a50c0610b817524a6472401e803b0142027c85e902f05f60b740d48b8682eb494c8e48175219e48f4a1694d7227e) (ReplayFast.packedGroup 6 0x18caa22c719288953264a888d10a85528e0ec90a2a92b11dc2039280a92716bc3c95465809208daa30c2550651512e38c8645288b1fb4a1dc95111a250b60688542a1a31adc11c4f3980ee4c5278bc477081e1252789d0d11e2e01940318f129e2f434479c80611e2d434602a805700b24342a14c6af00614ffe35b93ef807e08ea943c06f250d4e2e36b824ea6e71e543c7835d28c904d609a8368a19b01c486653458056046c9b9902ea617046404952fd80e651c2939c595292949be35086f49143157c40b88a08b5301c42d4526b913a221c1c0525f808a08ea929c30b06913b663618ed8a47b0124a645221800e08f28fbc04302d5472613392a504d1460e03a83c504d144fe02486c1073208f2875c8e90b9d42f602384c68a0b1414a49506b8a96145c990502f8d4a00c2266c6c3009a1332427c4772581016e02d875324e5155e43f834c83471b2c27a802b0d4a208a069c02d0121016e935884f01a6497c0d1902f0aae016c89f91c91f231a9436480990061304e013805328c116ce099839302d1016e02d92530b66209448f906a80b716cc40f929124d6213c02d8f911826460c02b80f72391304e2d98825123e155c93580d324be1b2442793cf0dea488434e86a10f8e013493791f7072a0a7c11e45b38b6643ac2ab81a3205e213c02d8f911826015c08c80592306024c91e86eb00b63e4498b94289827155c02d8f91034640bc013884f0232023a2d9c55700b63e440d1902f004e213c02a8c13104a247c40f92910b6644fc02d8f9100aa155c93580d324be1b2442790bd24a61bd49e7869d0d421f1c910926f23ee01341ca823d053e472407b9182a17b209448f85b3227e41ae2ab926b01a6497c364884f0dea4f3c34e86a1244249bc28b85ab1db301342654c1383320242411c921011d16ce02d8f91034640bc08c80d324be1a9402d8f9100aa155c0d1902f004e213c0478821263e00c48e445578b66155c87545b381a6497c02d8f9109ea48f427e84e124a5155e0d1902f00b63e449c58027109e0154a25805b1f22034c92f84f5247a207c94885b301a6497c935805b1f2201e403985568b67016c7c880d324be13d491e84e92629155e8c1882b20d5068e069925f109e016c7c881a309d213d427e84fb247a494c91080470a9612e499084c70d3a19fc35f913f0b0e16b498b926f005642f4875837b032604b4288d42d0445068e93580d324be1b24427805b1f22144489f86a50346472437a891f104a50da0d1c1a3247a016c7c881b30332494c27090ea8a23155c427805b1f22144483580530b66044c04745b3834648f493580d324be1b244278825123e4f3c37a92210d3a12e2288c511217a155c0d1923d01a6497c427805b1f22030403981231046304c048881f252216ca609c05b1f22015c97e91829047016c0d28f908a23208c835812300b63e4402281a3247a12a4107882320d601cc0608023026643ac02a8557109e1444047881f2522034c92f85b380e6016c7c8810925fe0c0c37585b28a23016c2888f90904701142ab91c900b63e44029926b01a6497c364884f062204540478823104a21fc48f834d279e1bd416a92210d424ef41cc926e90570c54a614557834648f402d8f91005600b489f92210d8612e62818936834749ac069925f0d92213c02d8f910972042c2ab936d004a068a2abc559024641aa25cc05b1f22016493580d324be1b244278557004a011c0219221217a1a8c37a93e5123e164441284b9032602422d9d4c32305155e02d8f9124d6034c92f86c9109e155c83585590346044c9b6455780b63e442ab802d1db1155e935805b1f220164069925f0d9216cc9c185570aaa1374064884f105642f40d2809110424bd46098ed9a4422e1e2a59392905749ac069925f0d92016c7c880590b6613749c185570aaa0304064884f10562e1c92985af1db2488460988bd104e02440c794cb0c1d3b6628b93fe98271a8c9854b8780b63e4402c926b01a6497c364884f0366517404890eb103e20940378133123e50648c182110046129c9e79220905749ac02d8f9100b2034c92f86c90b664e0c2ab855509ba49bc41587c124a520ae069925f24de1a84064882b12364bd498592210a96145c42bc5ad101520ae069925f24de1a8493586c9109e1bd22d9c05b1f22016442788c9104e068c0478511823e47220d1c0d324be016c7c8802b005a00a489f9221217a1b0c2a58937099a145c2d981a281a7016c7c891c9023e034a07cc6b50a3224da069c0d32392213c935805b1f223b64415923d00b22e1c274885709e613bc81792532442009ca0090bd1826208440f931f252203dc8c186df00e203e489f82dd00620874356837524de14448fb4c13a80242f402d8f91205e009ca224b87a4d620ac91e86cf00b63e4402c91c9109e2e1c91086b51826460c186824f10ca14644128937011e009c8174c13970e4884415923d00b63e4402c80d3109e3b640388c1301f3013407c4c138d6a146449b902f2392016c7c8913f0056023c410931f05f60b74018821d18261ab4153926f23ee0dd485e931b80964ffa49bc047126d2e1e935882b247a1b3c02d8f9100b2034c8e4884f005a4db404785550aae208440f882325ea4c7c948935110fe03dc26e9183170e44fc35780312617519c9a9863f0af22e7e2a188d11141)))) (q (q (ReplayFast.packedGroup 6 0x5542a96c4612a5a0e72b45c44d2a495a2639882fcad0f03346b456858b92220ab41c22505794fe602282f5047d0eee01686a30d960eec0488821103e4bd49a894670bbe590a1ddc6cb005a1a8c2fc85ed27f2519a1dcc3bb084e0ee2a61c05729855a06287965aa957012ca55567f80d204cc0dd818ca7eb51749fa8174acfb17fc2fe85ed1b3d59ee1bd82228b17162c127548389ee520ab3cc6a309ee164ab3bc419056559d605880b3039a0ad22abc1170aad2536032894cace700e4357934eace31cc40725387802e4e1ab37c15102922b7245ec8bd104e024ab36c1a5012559ae29d96698d464d4ab33c5032ccb15249905663808a1af417a823aacc3149c37e565f83e2023a490c4e912411446356837b0a214ade36a92b6acbb2c1c0688b32ac8b1afcb22538389de4e0ab2dc1272cb300ec05956578d3e0a0437a55558c9255524a3c079128d5956186944301ed594e1e8827707523062002c00502a5594620980b6ac9f1d6424b563b8d76010428d963aac9b02a437e564b96ba03445865649882e0acab23c1b10125513e02b944f01ed591628b9644abef0124afb536b80b24daca0956458b561312b12c02d2c49068e02c81a2a7a301942c94111817a04442ac93d0a05f0a1c817564380b21372381c70326f5590625384a90a5558fe1e387aaac7b1aec28b963b8a921322b1bc059051258dab1cc27d2c6f06dc04856358d121ce2b19c3ab1845214e429808a9047016434f829309ea1b2c41156318a7a13ec9a9562f8c0e16da493c92711764d4ab16d31f10f958ae36f8266ac530c343688057069a21741275323861a4c8ab13c751056d58963518822ac470a1c04c8910ac4301942768592875f1fe41d783189217194c231890aac3f0e5411c561d84aa104415d561b8fae1c1c31956198cba18f444155f7873257dab0bc2cf065d585631c85428e431ca4390869aac271e143c4869aac130b040789608ac231a2c33f8794ac1f11fc0c281e6ac1b1e7c26885cf0aba582e40b88ecac130ce4b03c4750e7e4a32b02c47f0316079ab01c1f912f958062fd85e9180d57fe3a5832aabfb095419655fb8e0a14e2afcc5790bc2166aaf9c449066e57caafbc6c1047d0cc612b82b2865b0cc421c832c8fdb18e4aa487ecabeb0cd4af9c2c105d157c612a83d6abdf1e641e955ed8fea5474aaec3f52ab957ae3cf9598863b1cfc18e4849891621243fa55e982460cba6cec77b0efe3672af3c41526f157960ec82e4abc7224444355c58c9e5712945c73f25161fe2af0c4790655577e3748264abbb18ec96e55db900253baaecc7810701575e23c92c2abab00f405955d388be4bdaae8c45f0ffe125a24ac45b082a1252ae7c07104c5565eacb894eab9b113c10c83f90709572e35e823aab9311e496055c788aa53ec3c0884b12aa567aae2c7ff25ed4e6e3d0835527361fd2ae1c2d706f957063bd95bf8f3e56f649e929aab771f34a8e87f4ab734e5c3fc528f81de4a3aadbc07504c556d635e8238862f090c18b55b386e2078296dd2db06fd56c6acf92d303c156be215837eab5b095419555ab86aa0f941bf55a990320782ad3c7fd0171569631b85f10cd5568e3d591c2ab43105405c416d8e5a05b2acfc7190c8a1f82acec6450fd9566e213837e8a8714b42a155998af2177c2e949438e761fda40dc81b1285565e471859aab2b097c81355938e561c8c34d559188de55a63309568ab1f11bc3fa54bb88ee52eaac6c8ef0ba5562e2068490ab1308941af839aab0f1974a8055858f421f324abc5790bbe1e7c2cd89570fe9560e06d80d50045560611282b2a56b4ad43ee48e590362392abfc25b07a155f632087cd29be1f72abdc48b25421f7a29fd4d30a7d55e60af85b8aad71194ab5557784820ed2ab1c4532ac555ae327956aaaeb1afc2645529842e54a2ab9c581027d55c6139914caadf049c17e556d90962392ab5c7fb2a9555a63cf87f4aacf252496e556585ee1af411e55638702222c4a787dcaac308941ce555f88ba5442aaec77f0f99556e12183b4aab30d543d082432aaf0ed444a895d2a01157e296855eaaab11643ef555382be0e7aaa8c0710045553e3bc877b1a29553618283b4aa971cbc97b554992a6234c33555478f425516a8f9500a9b70aaca6d55438c824b72aa0c665252d544e3d383552a2554fe22f9510a9eb1204a7a553d8dce137aa9dc6630a5a236aa9cc70d0a850e0e1aa8382aa6f1cfc3fb5521aa42156aa9ad2db070154ce4ad953192964b7246dc7f711b6157aa97c3a32a5b10f417c552b895e4c842a0952981920beaa93c0c903c1549632087790fb950b638c942caa471de494d552191b61fe2a8fc7cd2a3b20544ae551ba5925402a8cc5790ff2545e4428960aa2b12c49145513a7361fe2a88c479092d543e2f49232aa1b13442ea550b8cc613443d385dd0af2173aa84c7a70fe9541e3d08173076d54169429500a877115c38c86450a5a1deca1d87e0aa07198ca80c4730f421fd2a7ec355113953ee227863f01a253e60a881e0a9eb040c9d954f38c9619e2a77c4190171532638c94c8a9bb53740f052cb8cc611cc3d092cb25b92376081832e90f321e446e54df902a253aa6ec8d1108d536e01f80b4a9af029c09448ef91de2582a64d4c90fd9534e4668952a9a31b0411c54cf929e20543e854cb8a72) (q (ReplayFast.packedGroup 6 0x5cd6be4973501cd0ba622482e8ae43105cb9057c98022001c07357c78f5a480abe2c01d001e038ab8fc22b2e3d5f0e231878b0ca61fbabdec6510aa618b42de573bae765ef2be0d3c1007e0e6abdfd7bf0bfe17e46cd57bf980617d45f5573badee5ceabded6f71a795eee22d9388af731e7c7cd57b78c2e174abdac5eb1b0d56560c59594af6735fcb7f8d78af630d0c62257af8426084419557ada32243fc1718fe2a7830e6cbca823a85d74f04175425984b20cb2bd5c7a70ff15ea61919026af4f062c0c48022af4b5e8c03a8328ae430d74b905029af4a3ffc3e19028af4b1ee43da8ff8aa0b25243319504ada31f54b6857a3865e0ca43728268af43001c0844dbd8bf236f2bcfd569180d4b563b192d50f1d5e7647785ceaf370e7cbca87650f1d5e665538aab00455e5e9649746a4bf5e5492f839aaf2b0e6c360839eaf1f11fc1e9557f88fe55fab59c35d2d655b6eb6d978f19a54a2e331928aaf270ad415e806b260d5e4601e8164af1b1954bc6578f867e0ce4645578d8e5a1fbabc2c4752f090c4e238928511220c4c44e431d88ea03c418e578b88f607b2bc4c4572b3e4f04466574dae9a0b92940c47b25015e1e37387aaaf0b54dc650578388f64b02145c28b22995e06ba783d49e3f3cd478f828b1e795de631786250b6d5dd63318d7eaae35dd488395711e9d5dd6bbc8281051a43ba46dc66311b50fa61f4977518895d3610b974caeff019c0358328aefb061caca438b887a0e2c17c56f3ade631142018be0ad8b5b14622833d19a54e8e9d18492aef73d5c8aa827322215de679082751e6557e60a495f8aeef11841189736aeeb0fb42018bd2aee71ff4397875caee30a3c149827922b53cde13b8f36aedf1e849014f1b8f4e05cc78d576d9f1a0a1c798576b8f3e358abb4cf451eae09ec7c6576786ba0f42bb2c9550fc159c6b3882f6aec707ac03781ecaec31e843e5575f92924a14a84575da75e079aba1c4752e855d6ebac8dd30522376abaccdd11cf60a54741574188ea5d02babc78f07395d5637b869aaea7090c1f69146aea300ec058574f8dd201c4133574d82820e6aba5c6db0f555d2603393aeae8f11d4ab4573fae7e1fe2ba2c4751afe5d0e39f86632e564a243fc5741ae564a24a9b573f8e7e35fab9ec06903195cee1f78be0ae7322541dc573780760bdab9ac00b03195cce23d8490ae6301ac134572f88f64a0a9d3c2bd056a01ac9d3557f831655fab96cf572d864552951c48125455a9639596a4ae571cfc078831eae5305cc3d383b887d35ca41fe83e918715ca65e983e717295c6eb8d8d66ae4f11343ee431386261fcab92c22505f55c8e39882faae0b5c141cd572184aa5a3ab8fc15b07355c7639882f8ae37317c1218cf8aa6f198ca9b5719808e16dab8bc06700de0742b8ac1c503d55b9e10a96e6ae271cc49c957118fae0b34221545983065162b87c06701655c363b894feae1705fcab9570989a21572b83c7310ae954b638687712a595c161a9889c862710ac18983b4ae070d7c95156ed820e5bb2b80c23102b60e82abec7790bf255f2b7fd59d29a65ad2b7ec23127255bee0f680c12d955be63c7839ead4f1becb5356f788020fac5e956f587fe0fac61c56b78df65adab79c3ff08022e52b5ac6450e325ad2b78c24307ce451aa59c43d086652cab77c43d08660e72b76c10500455bae0aa8022a55f07ac957818cadd3284450a869aadcf0d7c01156e594ca0f9c4fc52d3a5a61f7ab71c77107455b8612b810706595b7e1a38345182d5b7619596d7065d52ce95f94b308855b6e19f834518d15b6602293baada711b4b69540f80e2503ab6bc07104d15b5611282b6ada711ac66256d186c2110ab67c68325a95aa6b5483a2ad9b249442a56bd88c25af2119c23305f55b2e0f581ed2d9301bc08456c780320632b62c347067e3082b61c06b04c55b062158318ad7f08c417d56bd85f25aee1c38442ad730e4c17d56b784aa02b415d56b5819e150a466c719119914ce1668532ad6711fc22155f390de57cab58c2252d1a0e6ab57c461044a5a341d156adacf61d72b55c4bf0b755aa621e82fe919b033c1744871919a21c2b53c0ad2d055a9623082332d3f0b2417c567b8e861d1434d56578caa5a7a1ddc4ed07754fd636b93f4a89f09e4a2756398d9a595ab1bc0572c7158262799636a6d713cc9b55345850e4d129a0c27b26814a9e32c92a68d5b1ab4b3d538380b24e0ab00c5ff2c0155863319608a9ff1184ab0545f89fa517a7c8c2871f21068e14681a29057015c415548f806e53fa9ebc5fb27ad0d6e02e948e841b08341ad480d841a2032a84c4732a115a060369680a71701949c5561f8d82587ab51c4f9281149ce01b9272ab3f115cacf4505809614129e9c27b27a5245e0318916ad4311ec9d953818ab21b3c18886ff0e8147a69c087b50f7a1eec8f453f98d7a4fe2a55c6bf2955539602694e4ab8b117cae253ff855e4ffaa46c52129194ef602693bcad3f1f4c2a28632ab5f56bc172569d8cca181433c569b88c6057c3c5839ead33095481355098cc25422b4bd6950d361f541b092a2ad2b09643a292d6ad2737dc319402f887210bc17c4005817a00bc00256918ffa4bea953c5db254d518623e94608c3b14b431f861cad1f061423f83d0ad1b10f4218822505f15546195832f0182) (ReplayFast.packedGroup 6 0x8c4b80838b073563a6c74920f09de48aac76c21305f163ae2768f70b1d313d427d9204b1cf18ec31b8ac6b1cb1af439c480ba642131440586bf0741638e7588df71bb23b04aad8ebeb1c31acc35b839cb14f629c5a858df8d6a132a2f9c4131005179e2f98bdd0bce36022f9c5f30bb62f7ac6ed5091a715aa602696a8871711841c558db939e0d144ee58d988c6584c3f75771aee2636413d82911e696366bb88f3d04ee3d72c6bc20f04220ae2c27c41702be613ac63c20f318d635699083a0b1a71324006869a92e3634c4b8833712dd634e1a2833f13fd5f36be680eaa92f17ec6b740dd81ba008a1afc35f292d634634386950e714fbe35e93eeac6b19fcb1a4c1187263042c67c15f02c202bac66c1fb03f22d3ac65c1fb03f22bd2c64d8c931960d1c19e8cc8b1972d3c19d8b20b1932bdc60e833f18755bae02196eab18f0844159552f88c254ba35dc6bb0989631621b842f0745630e01e96eb016963061af83a2b17f056c02758bd8a7a3232600c5fd18015aee0e381c129614456036803f016530062f285f1180143ce01f970e871b0e34b5d4b3f83f22cfa5c5cb8b07d62e32794c1bb03d53c7e794911521e609d41468f1ea22b3ca414a827f1e3d43ce791828121e13ca679490f304e20a2478f50f3a2b609cc7ae4f29a22a43d413e8f289e7762f48798275051a3cea879cf27050243cac5ed12d1ef609cc8b958bb8cce07ec24d81f515c15aa6230804700965aa2c5cc43d08660e8ac5bd68d082e53fa799d8b7228e453414a8f32b16f62dc7a7827f1e8d62de140827d231d62d62f285f11b0162ce3458584b1630d7c0aa813eb15f01bc0389766b14f2c8c19b8b0e960b0ce46684af195e22c12608d321072a16ea582d8af314e2c1460858af98c6306c1a18b1ea2ef0c44185917695e362bc57851b7862a46dabcac68b0cfe1e3ababc20f042a5d5ab24c06700e20894b2457578d321a1cbab56f99fd20b8c882555b804e046c41150d38bf617c46b6508b88e2556a582c33506722bd2579d7952df1064e8698f4d0326422a578caf1160a0d0457958af868a0cfc1a38c0cb15b0fac56f58ab8cb2173ac54c3ef167d5b1e00896c695e30cdc19d8af0b14f0cf419a8b0ab14b004c003816a921b11bc4869568b1471a5c342879486330cd418c57b7af6e4b7218cc2c10631628632987830fd5627e0ec909eaac71decab1589d86aa615ac4dc793306e4742c4cc2192231625e12e82bab12b1b043c8586b8ec61e4433f931cb06f61acc1b8d30b0d71decc35585189de2a721f8c3f1187230bc1ef8c44b01b6034c288d10b12707dc542589183ee2a22788c78102a23c42c47c03b27255e8600497a0b11b07040f5588b847a004c3418368b11307dc688588786ee0dd484758859faa3bbc1408feab0ab198c0789854af5711cc3d397ab272e556ac41c65325ed53e622894f8b103086462254f98c8653e2c3fc24307da5b04aad587d8f4230e2c3dd285121161e632985b4b0b7256c2bc8882aacf616cab3587783ee362ac3ad41910a15fd60c097f4aa3b2434a8452a1a5424d52944d51d0f9d0c6e944831aafe3103c05c555987c211d4aac442dafe210b40f058738502455230ec6610af218746bf587188e65eaac37d4d12b6a4f1c9de986da8ca5ef2c35c7791a5561a60098168b0cf0c548aa585189066142c32c4470701618e0b788feb0c3111c2248c74b0bf0824a26824cb0bb11343ef585b88a66092a9ad53530a51da63738768b0b31064ad358578582113c41458558e7e157ac29c4530fc14fc634593f0b0a360342008bc6b09f181c93e584d88ca110ac25c25508225a3ac24c22905f5611e11482b4aeab1be4baa58458bb20742c21c7a30bbe1f32c20c01900260422c1fc4c3009d60f603d81d0b0770f8c1db58398afe1ebac1bc77f1b8153f623894fcb06b119439b97d3257560ce39797d30fd15ff6c1997fd1a2160ce1fa83e51a7960c61aa837eab73095423e92d6877b11ccadc83bcb05f1f541b38442b05b006400580e4b05719843318db8b0531cec3f8558b88ee562abd5c6612f55609e6ac982586aa604ac11c22701460af2c10c20f04220ad2bebc1512fad607e11380e105f5607601d80e4a58711ec961581b86aa4ae4c098948b03305ccbf6581788f6605622e8496b0271e8418958118e5a1f9ac07c5250ae960361fa83fb17c1602e02280e2b0130d54bf68c06b00f1dc41c258058eea1df433e580382a21dfc1c058018dba1a6a18fc771063d5ffe21883d4aabb177caae57fd87d63412216c37506de10b41725477808651dc8fb57f1889e5fc2bfdc47b2d215fe61b882e4afef010c3cb57dbafb6518280ac4d120295f6e21e96988ed71dacbed57f586c65a62bf9c40d01715fc64208847113a21bc1b6c42b06da0b92bf7c18528495fb623987a727325422408c143029a2042bc0d60f030a5e04b4757eb85ee5f9635e97e4afd30d8c22157e7830255cabf2c03f04790c7e10b837e86370c7c214831aafc74ae49649568abb30544aec57e1aa0a4ae2befc67f0f2153a602694e8afbb2114445837cafb7002c1b457d98d661e421f8d7d91a0a0fc469e57d987c20f9c68857d7a5c60e02beac00b002602baab1c6492ac55f4e17e82f92fa3011407a57cf895a129c2da57cd808a010c1cd576b8f425daabe5c4792d21))) (q (ReplayFast.packedGroup 6 0x5154ca7c7bd1dbd652676a94551d4d651e35e86c1328e1b343e18e74b28f25643e18ed6aceb00fc1079675328e6522ca6ceb50eb23af2ca4d94b32924f3c747594b8d961b34735594992b24f3c753874b1d5d651e3eb87d5041e129c361869b0dc2645aca2ce6732871ef473b5917b22e65063e387bb1d39645ec8b8e931d3a4d5c3da8e9ab22f1f0cc8b991b8f7a3b1ac8bd3570f7a3b8ab3ad6751d223adca2a87c30f8e3a8475c93571d6159d636596751d32256476a87591dc159d636594550dea1a7434f96752f373a9c3ac8eaeaceb1f5c3ea843b087e129c34d86ed0f5a0f44b3a87c729ba147c0e184c90ace184ab3ad63b1d2d5376b1d8ec0a8e750c47068e0527a2384aa18d35125224f4c73994351cd53f867598ea509de376a7e0c6a30d423aaa7d6c6d704de0d6c646d2932ce516a622f99168a83159c2b987530ea203a42a0902a840f081cb3945418b5215cc2b380e90ea6150478048d584f601942c545418ae6159c07488d50ea21d343a9856d28e632342a0903101d253740338fad0d3e40647f0900d0d96019413d858b0dea0c0c48d891902124bd49a880090cca02c47e090250ce250c27e0d48f28ba3eec0dd8fc0a863019ca1886cb0dea2464a0c800900320314b8780b12cea2014155860503d610dc217843b25ee5e6c319823f0d061612a6ec0671f5a40227e9d62d06953f1e16f934e9f5f3ebc27684f120093ebe80184f7201d3eb699080410992131ca738faf01621afc32582b5038e646c2dc4541991a15b4a3985730ace03a446a874d0ea615047d6903128e640249908fc71fa5402680c84ed20193f5e08b93409f8f51cc14382df203213b42788fc71fae3f369e9830b0aaf155c4304fc78082132426386810c96380c812866d1f5e168431980110a7115062b9856701d215b47e682870d4a40243668fc70dea3e9c48d82df263e1502804c6a5050e3f7c7ec82df0d9602642a04fcd8ace15b4a6e8fdf1f4e3f347e393210d464022a6ec69f29ba3f647d18fc780ba3f1aa6ecfad0d3e017c7f08fc784f60c2c2c54c8d8ada51cc2b9856701d223543a68753327e3f1c80c8fd30d9603a414386a50dea246c98f854105be40c22a0cc8d191e087c9a796730a5a191c228803529ba15027e3cfc709e240627e3d01909da3f1c8124fcb85be3f2ac9fc06b007e0a84059593d850e0b7cb1296729f8f3f1c020900cb2774d3cb12d62d06a13f1e03580b10c0a131c8064faf808202c430284c691ab1d4c7fa45a98ae6159c07487531fea16a42b9856701d21d443a687530ada3ebc7e3993b023e1b2c149805900f603a45868b5f16ba2bdc2968455056e4c84b1286470a82402446a8823109600a40f0593b8ace15cc3a9875101d240aa7e3c4f520553ebe2b9856701d21d4c2b6947d203116a62b9856701d21d4c2b693eb2032159c2b9875301d23fd42b685670ae61d4c3a6875101d216a4815811f09ea068c57b8b0d16ba64ec14f8fcd10461c64016802916ce3f1c7d7864f26361f9ac9dc07b057a4c848188823005a40322d4c6e504da16a4815826d051a0a4c14a8fe31f86587c8c18ff10f823fa433681e88b171b342c559398cca11ec0f55937805a1a9ca3359358a4a596a202c19b080964be2c38166afa30e54be854998c1615d42c39498a7eb09c49fa45bf80d200f42df592db25a64bc7bc5933874e500ac98d1bd236213ac8d2592fa41a13e491a592db25a3e0c2779218b25b13ac2798f6e90bb019418680f710ba0d2ac95c12d000964a61389154b24f0e9c9489402b24b019c0585453804e09e4a29592380ae09e4047537f8dae4dfa493c53d0066249ca235921a3ca13ac8ee591fa44613ac91f591d8ca2154ac52c64b0b6959668b884eb22d55756c5295d49ebf640cb2c4f2bb23a3cac7af82711e7d6476c8e828904fa43dac8ed11704e645729d1c45d2745646e3138678a24344ac2759120b233117c3f459178ffe1faa977c6490cd64bbc94d591586aa6062aa9c35d0816554ac89c93d2e4d644622e94bab21f117c3fe816cb21b1b7426f590b87ea2432acbd5430f02565ac7ec79f0ba94886c7e84fb09ea466a132c26504c619fc9104239846e08e4003867f04d15fbe20797eead6f1044b5b43bb80b20eeab04c02b2c115fd620897f4b0571974c15570b82ae5c2aa9bc4752a6d5a76325969c8d5b00d435654c1806a5302b06c6632c1952fe03794beaaa35ebcaa855af889e56ba4abc66112ad544e2399512a73711cc9cd54cd82de5332af6c46f2bd964262398cbaa36f11bc23a8c1aa2ef0e7498d839aa08745dc81d9065061a410a8bbd177236e452ac83c42f07a962fe79b8a990bb62a4a8abc231317d3d66008800701d53cde2f185ef15790a3e147915704f23d62147c28f1e6d45267a4914904fa4632c82d8c70df9640e008800701c56406375869a8f1b16e42db878d008e1322169c2d30e153d6e7ac84ed1eb563fec7f8293052a13ec8c658ffb1f60a3cc7ed19f09de46a2c7dd1d909de4782b54d6a9098d63e6c7498eb9ece63ac7bd58f780ee07a2c7acf4f1e9213b47a558d5b1aa16f2c79c4630fdd63c621b842f073904de09b8164b1db083cc7656fd88c20be4b7e82fcb1df0cec486575b85023992bacd75b2eb10d7e2c0835eaee31cbcbe1575baeb60a3c1498e949e675dc4799570188c2) (q (ReplayFast.packedGroup 6 0x110421a93410d864f747488e7f1cd63aec1d5963b126e124475a82fd1bea12241708c76a7bb13c444dd91b1d25101620293410a12226c73f84f11d014d069a084ed09e23a8a9a0ceb109ee3a8244dc67f0dc2226c220843b065613a421a84ed09e239b47498ec31d460c34b1d893729ba124417e8df709120b84631489b9d22218e3e38eb0880b652c274803f100a042c2028e911cfe39accaa86e11d6e0c343d683a7049a51d4430440589d21f5427687a9007e20140e1867f0c26101401f8805021604942b493211cd23a3c705851389124d02202ce7d0ad213220d7c93705f905d602f82ab05420abc1368e951cde05d420281af074e0eac3d68ed0835f144c76987531d0639bc220843b06563b3418681ae8a2739bc75986d700ca00fc220843b087e0f4ccaa86e106563b34741830d1d2a13a421a843b092212242898cd1021617a44028ebe8a270c3443d4405855e0a8473781751d660aac74a826d087610fc1e88e41122a0ea4431889b1d063a543ea843508761f4c2488489080a34fc1b5877b312a3b3a0bac2af1d060a84737805f09d20aac0ba8513061a0c2c76692fd1c21144e7378e951c820ea421f843b07a213a4220851325fa0cac0d745139cde3a5472083a9087e10ec1e8844127b905d615782a11cde0aac74a805f09d2110421d843f09ca3b441e983ab02ea144c9eec329035f3a0c74a8435087606ba289c175055e0a8473782ab1d2a017c27484e51da20eac21f843b07a63a0c220843532ba0cac0d7c491091232ea0bac2af1d060a84737830d06163b34cae8e1080bf0abc02f81750a263aca0bac05f055e09b40d7929105563a541508e6f1d0605d472080650dae4e2ca0180f706b60c0c1d393dd27e63b3249fc7b31da1144e15782a10556017c741826d035e4a4474a8e6f02ea656c72041758fae01840ba83a901ee1b1c12585131d99017e02f834f8c5610ec0f5405f84da0abc15082ab035e5074b3a891b25ea017c36386cd127e652a02fc26d05420aac0d7941d2522017c1a793d3049e094418193dd04da4a4412883a70f594f761d3826d035e4a4407b935105564f7474e8e091d32657474894318f4e4dfa9eec26d035e4a4407b82ab086a18ac21d80951c2a3b7ccae84911d761224b3f8e31034e4f7405396fb03b238029eec26d297e02ac5eb434f84da0a8415581af283a00fc1a7943132b24f72a18ce6700d2110421a862b08760caca188e050922049424496fb32d237b4c5d80b1023a15b45ac53dd85420aacca2434f85420aac733834f328524fe21f843b05420aac1a783d309521f5c3ea820f0a121a6c73486c11cea49cccb1434f8a1e139202fc93f09ce24fc13682a1055606bca0e92910fae017c032834f27ba0c3466c8eb6a7bb0194c99826d086a10ec12683a709221224cb081a72cfe38921a7c4410faa10ec181832b049a1b841d387b280bf0a841559933127e000413682af035e5074b3a891d10fe246c97a803f088210ec1078e6b00be3814cb2830306561b842848e692cd214ec244834f0696047416a93dd1bd96596cb28e6b00be3814c998069086a10ec248848932d2659c53680b101f65e9acb3c0ab091218ac21d96fb1bda04745ab84d916a56596c9984350c5610ec248848932ca65a45eb80ab32ce2b82cb4c62b087602b40538b4f32cf0474b7d8decb2c333240568bb0927f0a84155893f32666584ca15965834e658eb3f8e1cb2c30194cafc7bd1d7564ce74880651ccd24fe15082ab127e64ca3edc7710e1a1f6a49fc82d127e20b4caf99171d39657e41683ab0f8e3b1acadc50f1e7164ce21f843b05420aac1e9826d035e507494887d7088264cc194995b32be4f4c18699571c25657e3eb8e050622655c7395933887e10ec15082ab07a61104c99995b0656657628792fcb2b7143c65e593384da0a8415581af283a1f5c18199331cee0c3476f99578dc61d1ac99c2ab105a645e3de87bb1d2550769488e651cf61ef474587c71d024f7c73f99330f5906be15582af0fa622cc0d78e831cf61f0c74486c10f7a3a2c3e38e8126ae39f497c86a30b0e519c2d780371c3d06be48c88b305560a84157826d087610fcb3a8e951cde06bc75999170f32507449883ab07a63afc72081c32cfe38a474a84350876124424481a71795645e15782a104da0aac48c9675116606bc7598ed1322e655ccacc6e132a9655e737844108760cac766894d1c22019c0928109018237e474a84350876124408e8489163d65563ea87a8b2a319fc3d45917855e3b441508e6f0fae0c0c1868ecd19b31b843a345098fae1f5410784a70d861a6a0d7c2af054239bc15587d7088218c4315843b0c4a18bc10784a90a123a940d78ed10ed24f7c34e86c104523afc2da8ecf0b1e4fb425a80330a7637e49ee850f065238441858cd8835f0abc15082ab09523a543eb87d5087610fc107879907a606bc34d86c10f723b3a289c3030e8d06be73783ab088210ec371832b1d9a0c3465e80ad0a26330c5d78ebf0b8e06bc720967f1c5114262548e6f1d2a1f5c22086310faa18ac21d8625087e083c36185090ed21a6c76883d30dc60eac1958ecd061a32f2b3ac7d70c6218ac312820f2cea12a4ca386c30ed2645aca3d9471cce3a3c36693ceb28f12a43eb86310faa18ac312820f328e1da434d86e332a2654e3de8eacb2a3) (ReplayFast.packedGroup 6 0x3ad2609c6c3088210d4312862f1db224dc2dc82fd331510161258a21055a20ac609804d0a12382c28b963d08264c8420299890dc252fa995c7b500b5304e510882b09724a4448c8865104a217c97a805704961f5c3e98c1309d2142c73f8ea128a658e401696691bea3ad429d86bd05ea1ce2609cfc104da304c01684fb281a034c0478587031e185433b811f1d19304e3e98eab0f6a3abc75686770f5a103440144b980ae092c510826d097213a427e84fb09ea304c41593ab045a4d9473e8ea101ee4caa9b2c4a70d9a015c12883a70faa083c9b280f72862662496894bf9d7251be3da8ebaa8631f5c318862b0c4a3b7475b876927bb1ed476f53658fae18c431586251cfe3a243b49364a7574eac7058e7ca75703dc7058ea1265766247544e0ba77a381e0268441086a660a609ce8101ee4f7225cca210faa1f4c709826d1442092c25c89351826247c412998d00ae09b4510824b097224d448f882528a6246407b93d30d9a09441d394c306063aa47058df30182381c9f38e3b00de392475094190216502c04780291c4539263eb99569c0f3aa43eb8cd91d59304e7e0826d0d9a1bd249ac6cd00ae39f44158e8924de1a8c48d891f25ea2094a06927301a6161c70f818f00920e4c0b48133033238da415c7d50fa6384a25cc24b144209b449a84b90d9a1f543e9926f1c263a2225cc5090d9a015c12883a71232247c9a8882509723a1c37186e11cfe3a2c9f394131c6e3a040e2882b1c0e304c8358dee905701bca5f940b021659b470f44b99056381c48f882512321b3402b8e49021612e408c8dee89734d44361906b097203047408e7f28ba50640378e369c93023c04980271bde41ac0d98e809c7b1b0c3eb87d3072a089476b8dff0aa21ce270ac06f2655384e1ca9894926b09b402b80f704964f4c28494c306061b3449a8919123e2094a298e130dc61b8470a8e0d1d7637d49f3812301825b2471e4e158a1209b412586cd27a6015c07b89351232247c41294531c261b84371935104a20e9c51082ad00be4dfc3a68e151c9241ac3d18e009c934f4c76398e31c1e4f9c09180c128de38fa70ac6cd28ba517ca098e491c623854037940a9c274d443618e131bfa41ac25c812301823b0c75b941928ba01bc722493584da015c07b85090d8601341258a21055a017c3eb87d50fa658e449a86e11daa58f42a48ec30e721f04b6a98951db924d6b1c805701ee14249d586e312694eae28486ed2cce3b5249ac5090dda1d4c3a696391db5092e51082ad00be09b41078e831bb639bccc2998f2862129c02685090d8e1b8c3708eb31da224c4720998110ca24d470893ab0495660602b8825118e514ca098df920d63afaa18ca21055a017c6ed8ea5005a663ccc28e6f1d0609b41258865104a6602125c0570fae092c76886d5049e094418187470dc63acca1888c9104e6602125c7d70faa1b849688747074e0c0c125598fb30a2884156805f1bb639bc02b8e8304da3b3407b8865104a506c752998d805a6602a0dce6f00ae3a0c76680f710ca2094a298df9008a231c368820f094e1b0c83584b91d7e3acc9c2855928ba384472093ab2835662e1c993bca75701bc01380291bf24eac714598594420ab402f8ddb1cde3a0c1368441087613a4cc28ea51fc213e475f998906563b341868e6f0da2127c21d843f09c254f472083db1da20ecc660879b0e7a3b4cc2f86a70eb23b2acc4c7d7088210ec37192fd06521d1acc2c4e914420ab402f8ddb0d863b64cc28eb309e63afc2d68937330f38a40ec8df8b30b142451082ad1cde017c6ed8e8332fe1b8c9de8ecd0726047c7148029034a513acc1d06b2c7a0bf2cc0c11f3245506e73780571d06110421d832b1d9a03dc4a688651c2220940379453011e506c6fc597f8d8665fc25c8df8b2ff110421a80c92cce0bf2cbcc1b101212886510805f0575288637b8a20b2cb1e7c7734a21841e1adcc00996514421f5c3ea85090d3665e4cbdc75b1d7965e621d843f32f200b4277995507a665ec21f843b07a61bec3d08a56b2fb1e7c9e1597b9d1639dc36b86fb14ae0fbc8ac8ee7061a1d3c76f53c3a7864dfacbcc75b1d5d6596cb2805f1bb665de3ad8de4b0031f5c3ea84a9300165d609981bf031965ce3eb86310c5618947568ea109521da2cb8c7c70f863b12cb7c1b70356389acb6c6c30faa1f4ccb0596b8f863782cb4c6e11bbd659e3de8de2af2b1f4c3da99171d3616acbca4a2194423a3c28499650dee3a52510c05f0576017c6e999671d2213bc10786b70dee39ec73387d708821f5421d869b32d20cac74c830d0df62882cb4c74f1d3d659e3eb87d5041e12a4cb28e950d6e6002cb2c05f0dde0aeab18c0270d3e58c2cb1c7b90f7e3b3c75f99618b561e3a9eeceb11d463b0c371850881a713ec069493f89521f5c3ea820f0d361b0449f87b327b924fe3ea893eb2bb3afc97a96a2b2b713d427d8ea0b28b3afc27a8dd8b2873abc2778de494bb1e7c52e5933b266376475884ef1d4564cec998dd509e63a82c99c4eb09f2375ac8dc7d52e955bee7338e99326603dab3ac5af0f1d4f763e18ee280bf017c1a741759d3e1ef4773405f80be13a479c81749137650444d44058ace4ea43ae417585420aac02f817504da13a401f840527ba2014a3ac62b0876507609281eca7bb10fc21d83d309d2))))) (q (q (q (ReplayFast.packedGroup 6 0x17208ac7b51bc1017602f94e50d86110421a9667035d014625487d7088218c43ea862b0876189421f820f093e045435184fb049628843b4869b0d8e1b8c02e805100ee01cc0368dcb07b60ccc6e38dcf1bc6377c1d983150412330c66082530e7a1e94a26405d822a13ec107824b144213a427b805d1b9e1f543eb84a90d361b8c31586250c621da46f18dd900be10ec21f84e11b960f6c1d98ddf1b9e110421d832b1ba209ec099405d841e1f543eb84a90d361b8c510805f088218c421f862f007e445411d82d500ba4f8ca20813f0046560c09280c680bb042c76181251c1e3a04736827b00ba59521ccd441039a0e7a125c11509f613a4095c6c10d7a19fc351849f074a0774028807700f201b46e58dcf1bba37846e386cd3312377c37f831502564f346f1412b84121d7c1d9867d10ce094a08ac22d09d204546ed806d03ba017c11681151bb613a4036803f222a12a41078a21047a39bc002c20906d602d40c7849f088218c421f862f024a049c7088df9018e017401198c3025604fc714800527c6164475f422d841e1adcc00411589f213a402f844108763afc9e68ed109c2390408a942b1cde0ecccc48ecd1d060cac13c8133861a306208ad3cd087610fc9f583da80bf04cc11684e927d608b408a81330546017c6eb8eb309fa13ec758824b1d4108b645e895902660a8c08a822d1d660a7c748839904da386475b8df328a938663a98ebc9c1329b42b88980917b08b408a8e7f023e0e62116c39902660a7c151820f14421b0445e822c833f01540cf80d2917b22f408f8e82917b047c73d87c31d1108b6136813305460a7c1cc820f14421b0470489590dd608bc116834f0c4a18bc98b85b51c6a00b474a8ecf1d7e386445e93ec9c6b65c4718ce9b0f823a4a70cc18f276265ba4acce09022a04cc14f82a3041e3a847478ea514421b044ac4e09822a04cc14f82a3041e1b0c2848a210dd23a44caf8eb29be7247c412964694431f5c3ea84a9320125663e18eaa87330454099829f0546017c3eb87d5041e376c6e98dd709521bac6f9869a822b045402f8a211baa256409982a31bb61b2c14f8dd304da1f543e98e090f863784c4a878f0732161c9f28dc89c171cfc6684e0982660a8c02f81151bb60a7c6e98df38d8265aa510c1330546017c08a8ddb053e374c28486e932cd092e099829f086a10fc28b824a92b304cc151805f022a376c14f8435087e13a427684f11baa3764125c9591db104562678133053e0a8c02f8435087e045412584e909e63f8476c8ebf12b316ac2d6839f1c15216e21a843b104f19dc24893a8896f1d4c769424b82660a8c14f81151d2a092c3608826849704cc151829f022a3a5402c824b1d4a12dc413cecf0f72101476844b7805a04cc151829f1d2a09b43eb87d50fa662543c782250732161c71481ab0122208497a9937096e3b2c29d8738849704cc151829f1d2a1f543e985090dd2658c76841158266045428486e904961f0c3e387bd1d8e65b4771424b8266045428486e9053e5e5474e411589ea1b2c02c8133053e09b412588271cf63a3c74d885b045608949e7802d1236247c97a88252cd2023c29d810b023604546f893ad1c11209e1258133104e25643de84051dc5256602c813304da1f543e986c110b60e644ac80d310424bd43c785871c2525660d5819f1c3252f43de8e3090b71f543e99894904f092c7558827031e06dc0d5819f1d46388c71d85af10b5209e1258eab1cfa13d4365805904da288446488c7104e247c048930b12b200a46f98ea71c460e649fc4a21826613d45108e3b32a6304e3ea86e9079e1eca510c7d5122e5144756424b82660a7c12587c31d1d092e1368133053e13d402c802d0496247c412808f0f86047c73d44058faa5142125c6cb279d04ce02f826d1442092c2028dcf182639a427d943132964f3c48d92f5080a092c02f8dcf182639a427d8a2104da50c473583bb1cda20ac73a92731c3a0124709858703960e4c0b481331c6a016448f88250332034a2d9c0490b6550c64158e75279a1ed473b53cd8faa38f2609c4051442092c6098e6b0c56129c10786c30c4a1f5c31887691cee20ac937c7b51ce9304e202824b1cca017c6e78c131cda49bc01380291bda38742a594ab0f8239d2937c4051cca017c6e7811f080a28841258e6500be373c6098e6d0a120ab43ea87d3104639c42a487c12c6a39d4b6a989498271b0c28b89372cca37b4aad8e7089731f54bc3440589722464948805f14421014125826d105637843da8de30f5a0e9c1e493cd1b9512e602f8a21080a092c3e984b91baa20ac6f087c11bb2379433b85f31c1512e602f840504961b3425c8de10faa1ed46f18c1309da375c71ec6e70f51304e13693ce897320ac5104405944220ac12584b92522246420284f504da304c3668fc10de9304e125840509ea12e494889190d9a2884136882b182649bc7444c139442092c25c8865104a4a4448c840509ea20ac02b94532c7250c43e08dff1c7a304aa18c6310c56189431794311c163b049fc9692a8631424267824b14420ab42048e3d0f5a1ed4376874d00b5304e9fc8ed6880b12e49488919049628841368405182620ac36693ab09f64f3a9d5ceab0f823a8a709c6a309f65032609c7d50fa6384c60996671d724d963e08eb09827304c27485032c72) (q (ReplayFast.packedGroup 6 0x18ac21d89f2900f1f54374963e8f0318ac21d87ad079207aa306cea51c5249cc459929126a2655436386e90dc239bc7668065270a18343d6475f8a4a37cc05b45b383fe0c1c2678ebf1d8e1b2c2d9460d874e1cfc12945b390563b147518ebf00a218342d9875f1c4e1e046ec45b38faa16cca288e6c8f03014402f86250fa618bc89f83930b6a3b14a048c4f18921e04613475f9d46014402f86250c5e00fc24c941f0b6a3b1473685b31c4e50fc1c981c730d118367518ebf00a2017c312862f0ae214ac24c941f0b6a3b1473681691c4e16ce2ca93e504f63a020b4c03f0726071cbea816883ff0c1c26781ff0c1a16cc75f8e010a5516ce30681ff060e20ac29285b3022a376a2d9c1ff0c1a4ffc415856d0da60c1c028805f005a1d7c91e81cb0d3a1af4403944d1236246497a9351281a245c2c385b31c8638dc411c11f1045201e02f923d0d3a072c02888071c82245c46092f5294a5032403c82b1d9e017c91e867f0726072c8c194531cde22cc20f9291074e3a0c13c94028ebf07fc30693ff105615b418380510c4a18bc2de875f1d9e38a493988b326a2245c72081c50c1d1d7e016805910561b4c02886a3289a246c48f92f5104a1d7cb2f80d28ebf0144149875f24e63a223afc2931c3d18360ff83071c7a4f8c415834f038a1d7c40385870f6a1832a26c0510dea0a4ca26460d8c1a19dc77248078ebe0d3c0e2805f276220ac02886250c5e201c91e85bd28ea0452403c6a300a2017c33f86bd23061ed46f08ed71cea503497096388ebf0c1c1a781c500be4ec441586d309420144312862f1d9e376c355875f28a622cca3794750b7a48f433f86bd23063b2c7378209100e1bfc76687531c5951d66248be70c1a020c2b98b60a8df161c2ca85b31c51514e355805124e6503471485870b6551363da8e889c7b07fc183805100be3afc7008dd91c7a38fc2e68c4b28130a4c7404e3d9d460c1c75f81ff1c023764028805f28120a0473691830cfe38f2a04c6d3279e312c48c87a72522500c61a83c51cd907fe18381ff322e3afa993cec5117b1b0445e41ff83fe0c1c42d8ed29c73017c315843b2eb227ce9d881ea83ff4ffc18381ff0f7a4c9c35180510eb21d4c74b8e7b2eb23a6449393d10a4a37c47338127327d07fe35186d30942014402f93cf1236246448f9351104a245c3de8e392762374c02c802d2c86034c04781ff0f4a3a7c3ac87530cee3a5c74c89f30dfe243a9ffc30727c70ccc7524e0189323802879c12521e54ec601f852527c54c9e3cc8e2d105605d291ec049264d38f63da88bd1d8938b676987b51dc938063da8ec4860f0c1c2918e3d0d6e014471688bd1c023a8c76293b11c4e48f43dc8e92a7631b4c02c927311664d443cf84dc9c0338b43db8e3d1c5a0c1c29187990d6e22f43df941311824bd40288eab1d36380491e85911c5d3806c9b87571c014db636d99549c5b1f54716932d8db61ea2716c75b1dcd380676b8ec10f6e016a45ec05f0faa1f4c89f88bc9b1b3b7489f8e2c99af3ab402d853d1c01323e7578ec928123b92183ce3d060e017c35b875100a21f5c22087d50876083c3ad8c8f13c61a6c74686df06564eb473c4c8f8eb64cb436f8e7904f23a32183ce3d00be1adc3a8830700a2083c74387d70faa047c57b898704f21a6c36f8e72860f1d4471e8059099e01441d2812327fe1b7c36d83071d0e39cc76f8dfd04f2514c40f81d9252238b404a923d2df50c1e3ab83a500a2017c71e812308821b3c0858631086a18943e9855305fa0c1c01293b119ae4db46cb8d8d289a323a9d8c43508761cfc9d8544d866a1c6474253ff8d6e017c3eb84410faa10d4107869b0eae003c17e823aa763040c3ad8573092e33740fd8cc899af0e94028810319ad4eb61868c1c9c7b1d5ccbb8cc180be00fc29393ff1be643cc0598069198137ce22084352add22f6bbc878e80a313a445e8df31c7a4c849d68050a65b017c996405180a265ec6f94e3d9be64ec407c8e3ca76337cc028997b117a37cc9d6c75b328541ae6eb8eb71cfe015c13c811f2ca938f602f86310c4a38f4a7287570aa538f622084352d1137ce6f988bd00a213a47f08ddb1d663b64279994520d616b4cc34df3917a0144274805f086a38eca748ed91be638f427a84fd1d6216ac75c95530f5a51ba71ece3b086a375c2788dd90b563784aa987ad0f6a378a6f9c051117a38ec27493211be638f46eb84f11bb219dc6f24e3d89ea13f475886771d7938eecad8dd709da37526f9cdf3117a01442748441086a1cc417e854b0c2664ca6f9cdf31c1e017c318862b08761894a728e3b0aa65b640f64e3b886a10ecb274e0f8936381ec5d8aed03e62d626f9c051117a13a402f8441086a37ccc9994e52642037cb3282fc9be722f46f984f509da371c6ea4df380a222f46eb84fb1b8e3a8245ec43b117a019c315806903dd371e02f8e0729c9330621d862b03dd25667208e6f087610fcb298e94917b00fc02f84e928ea02ca1d2c62b087607b202ec3a9091230ca028c4e900a24ff402e405180a208b41d28ea5045a017ccbf94e4874b014427e805f074a539428488bd0f7a1ed4bca882b1c0e3b1245ec62b0952083c31287d70c621b0c3b4805f29ca381c76343a58faa0ccc71e8eac86671ef43da8e8f10563aaa125c7b51db901760288dd509d2) (ReplayFast.packedGroup 6 0x144377975928aa247443f89191256246c97a811b0d92001437f873b0d3e017c220843b0c4a1f4c31784b5326e4f943af8dc90e8244fc3b4834d0a1616d23b4c70d18b2312438c875d0ada0d2c241880284970144377975928aa2464495891b25ea046c36480050dfe017c220843b04961d7c3a0834d0a163764458858f1b9244fc6f0475f86060c344a38dce84971f4c02f8051000a515448e887f12364bd401696690e76046c48f882502d305a408f824a8c1b288470e434d8e761cfc9f5832b1839092e581871915f61cfc1a64169888210ec08581233246023c1978053128e381208dc0050e761a7c01b80511d42249c6fa811b28aa246c48c891f25ea20940b48dd7005a64dc306824b0216048c04780531c191836028805f2fa23ae43e092731d6238940e58393325d092e02f843508763a442488489023e2bd20b4c0371d42001434f805100be05a412599351d621834458913f1c4918367588e911d4210d421d86250c5e3ae42da84910b1e1224620424b80ce01aca394169806e3a84002870d00a2017c312862f09323ae49398e2502d2071c1c985b50ebe519208dc037052209ec1498e911cd6046c6eb4005806e0014ca6411ba83e1264a5f40338f6a3ae2002c05100be1f5c3ea820f095208b41258ea51d96598c35e8df914421a6c74180331cde1b1c3718ecd061a046c6ed803f00da143c88a80050479046e13c811b00ae4d2cc91424b89521f5c3ea820f04961b8c34d86bd0ea63b6a2d9d3eb3311092e107824b0b66288435e93eb0a1e20e22d9c05f0c5610ec1dd8e6505020ccc6e843bb80be18ac21d827b0526373c199c50f283a4452125c33304960eec742860d25c216ca1ddc05100be1da476a966327de0eec6fe8ddf0aca15ac08d8af68ed3014402f94551236247c97a88250b661da401680331bba5a046fd47698b661a8c028805f28ce1da411d82370cfe1b0476b927327da38ac76083930a164c5c74b812b033e390a3b4c051007e01240228ddd1c5637ec0a4930a8b67014402f95cb07760094b354333806e083c75386bd066665ca125c4a900a21f5c318862b0c4a083c2d9860d3292515435e8a210ed2651c76f882b0495183602894551d0d16ce2d98e850eb23a322d9c9192522246c97a84a900a2017c3eb86310c56189410785b31daa598c35e8dfd14421da40198e731dbe4f9c72284e11d8622c49f68d8c8b67246494885b100be110421a843b065616cc3ac82fd1ce25a0418694c31bb916ce028805f1cf20c34a618c1d0a1e37921ddc7d70fa66392183c779189d00de01b85d9117a183401b85d9275600dc2ec862f0c4a16d430685b3060e133c028805f0776208c45c8c490a5605a43e086cb27ca38ba45cc58f0b2237840b48e2e904727cc30646ab8f822452306c5b3006e176418384cf00a2017c312862f1d4a18342da8ecf0b1e312429586ab1172208c72085c518ad22e674a8ecf086a10fc714839f06f230aa306c0370bb222f22d9c30711723a9401b85d9099e16cc29580510c4a1f4c31788bd0b6a3b3c6ce87c50b1e1edc68a8e951da20e4c30648b98b6600dc2ec87d50f821eec45e8de11dc60a04a288e74907337741498e848b6700dc2ec88bd006e176418386250c5e16d42d98ea51d9e1aac3e28e94904700fc86746ab8b1e1aac02887d302d238a4a4788b91072208c72085c528721dec6df4823807e017c315843b283a538a2d9c0370bb218bc31285b5007e014402f844108761b2c7e088eb1d562304a2e8e4713e616cc4118e7493e723ac48a80369183014446092f5291e38bc0b489158f8e3a6a0b4c05f247a0e4c0b486bd1be65192475c7c1006d16ce03594e3078a07fe09297a32d8500de2d9803703fe23ac3e18e9291d707fc01b85b3122a23aa4a6c555113d24562d9885a91d71f0c74f41ff83fe0c1c76887d532a207fc1838ed10b663afc752803711d6101474a805100be10ec21f8e6f122a376c29293b11c820f4471c9368922b0194016827d32aa1b84766894d1c22245440f9978922b4a4448a94031c820e9c0df8e1491d73a54752877100be1f5c3ea84350c4a10fc317820f073e16f4714823d06f21654007803f18561a6c6ed86e904fa39ba01bc5b3060e23ac75f8e3911d60c1c2d98ebf1d9e1f4c36087d503fe3b443c789f31d96625402f913f1d4a014401b8e82916f537c94d40378b0e38a401b86a728ce22dc43f88b326a210d421f8ed30cee4ea43a984831d9a249ca1a8df91c22497c16a834b06060c34ba78e6e93e71d6476948eb91d61a8c34f979a91d716cc0ff805100be18ac21d93e31236246448f92f526a220949938e231d363aac71e88eb13e63782475c6cb005a50340cf964327064d4c2bc865f0a5a18fc4754e238b6607fc028805f041e1b0489f8e9d27fe3ab47478e23270a14946ea81ab80b200a40d58090a70b4d4494887d70faa278c34d86e90dc239a475493850e7e4e2a9ffc05f227e1b0402887d50fa61e3c2c394671c26009401b8033047637246f385252cc6049ca4c86050ebd4f8e99386cb00a21bd474ec5b303fe4f8c74e840500be10ec21f8e670502374c3d693b107a14f8e02f862b08760a5413f93e313e6373a9f1ce01080a378a71ec2911d11208e13d8e888b6716cc0ff83070f023b447568e011bc600b477387591d16208c02d4e0180be))) (q (ReplayFast.packedGroup 6 0x2784891800f002e22f427480b5031e02cc085868d2cb6049480791a720b240bc428929127a645b40ec826904ce42a41d383030376000c86e49e1894e278449f89f3a36613b48ce49e189d21a3434286fd001e005c45e84e9016a063c059810b0d1a12a4253965b024a27842768faf223e414c817885125224f4c8b394a304d2099c0dd83a70606000c86d49e18d1a005c253920f225a406c83082dd1f5a45ccb07826892b344b416f9246928f0b7480e493f89d21a3434286fc924f0b7c64680f6917b129c25488bd11821d6cc9648c1b1d213cc27e84f9240d22f645e875b124e12a425388c1126b13ac2788f689267134453a492b958e1dfc52549278952129cc75491d894e12b4c3c49159e6e2b2c2ee8ac091d7134470548c19eca22fe27b8f72917b12a4253992c917312040f648638f3e016a41cc4ab095a19bc33a86329057008400781c902c5208e032830d126603da3e8d6cd0e3d1e9694295368a7f192429f95548ed312040f5475faa6e2ada363c6512f9d1aae22d84968c1b129c2dd87710fa217b456545a98cb6196455945138bca2af2284c4a7095a6292147c28f229112de3ab82fa87870f0c45f44b587560c3412643bb89123f5a086c06b287d022e086808a82231b2c085803f077604442748127024a40148ce9053078e459c25b84b523ad12de0358669290d12d6035948726121ef490b43c7817a4ac21ddd19d0556475c150916702160494289905282231b2c0858127024a40148ce9053017a044415092b122cd04468ce8127200a04948298111242602f4365803f021615c482992b122ce1b940359731016a061413543ad8d4a1bd21a6c1c12e790cce7bd8f27050e3d32183c6650cf10a4691098f484ff1e2caa9424baa821eb20eec6b90fc64ee20dbc54f246d06be2db95750b71067e978866a80f300e4a33405f8c9e16a2028c2df05064d3a000c05f00021b0ca728441086a06bc00081b7033e017ca748395227e142428d85190a0601e400085190a36067c02f94e9036e0e54284805103ba1efc3e387531da2376cbac86e9283501e67108e951ba63a44ca086e91cce517c1408078845b3a7c0eec7c71da5067e02f800129ca077402f81b7227e067c713800129d20e5474985090d8e0144990851b0a32140c6ec8ebf1d6265bc014829500b20244412891f0dea1a7c76087591d91077622084350a96152417e41b7833e017c00086c30c4a18bc0db923d0b723b642b284cc836f067c00081dd0a3206dc7188e94836f00040ee8519033e08b40cf81b6845b1f0c3558ec4836f06dc76741dd80be000421a86c329ca11040d7d665035d06de3e28ebe833f371c00041699d821f1c74b411b8236399413f8e7a82573adc76f85c31d85046e13d82911ccd01e640f99270f5900de0ba8ed2800b0c0c7244001806e00143868001023604ac75980791bb504ae1168cc11bad046e000803702363acc01b997a823708b4000811b1d4a00b4028805f025616c474a8e831d9a110421d8e6f06561b44186895922b213840db8ebe82570004095822d1d06046c7668ea500a2017c220843b105616c47678e6f0656015c18680f7183a217c285995c825708b474182790b6239ba08dc001045a12da000c00102363aa43a98eae8237000408d8037025605a46eb8e911c02218a095c12b02d301e46ef87531bc904ae41580371bae3ae470093648237000408d80371c323ada08dc001000a1a7c028805f023620ac0958edd0fa605a473982812c721f0448d8ec325ea142c183993682d350ac1e393dc82571f5c3718747060616c409582932eb504ae028943100ae162a08dc0010236142c2d9850b0dde014402f843b087e3a6414a812b262e4fac1e88e45186a0eb449f412b8dce653a08dc4a900021f5c3ea820f02361b1c34d86c10d563a4c3e1932682371bbc03d9759000a1a7c02894f70dde01ecbac84a9000a1a7c02887d70faa083c08d86f5123e20940958ec30dc61a6c3608753191d04ae02896a3049606dca1b411b89521f5c3ea820f1d0e3a0437196a30d361b047444001800a1a7c377805100be1bfc3648001023604ac0b48e7d1ba239ecbac849f005a077437a92f5123e20940cf8e37069a3a043e088b12c6e0ccc744434d8a1627842728c4b121e1e94745433380be083c360913f0c19092e02f8e8f1d263a6c458913f1c410776364869f00a2083c48d86f52c720a547338a210d823a6c3e093eb0a163a4a0b4c12b023601446e885b11cca0a0449a412b806e39fa08dc0371cfe01e602f862b08760cca000c0050e1a017c08d8001007e01b428791151be6077411d400182361b24002869f00a2083c0008dd505261bd448c9291025639a4375807914424c4c360850b275504ae18694c28003046c002869f00a2017c493824b02d23714be88de100024bd448d945507761ed44038de28003014402f92731b9248f409593ed0f6a00046f1859325e6373a095cdd90a1604aa0b4c0510d3e249c39d870d00be1f4c016829328aa246c48e891f25ea21fc412966902d2014402f8441086a0bf4b0f8dff24e6379c1c9946484970014028869f124e046c377805f2eb2515448d8919123e4bd49488825069a092c6e28df1005a067cb348de9096a0c0c18689471bd912d6002870d00be083ca618ded14424c2427086c119ae37dc3db8dfe869b) (q (ReplayFast.packedGroup 6 0x6dc8928351024a029c8d4905b13be08f4a7895c922de0c2c4ea4351800613dc25988bd09d21a14254800f327e0d4411f86cf13022824be280cb20211b3e0078017016617be22d92c286a312a400184f7235245bc007801709d222f405983510a9b117496144bd88f24d8a1a8c4a9000613dc259898106a20474808435189662604254800309ee15648f088bd094e12b41a884bd21564c042c88a7a897b12a40dd90df03f20ea4544954114a10d46007801d01c906de254800309ee15648f08eb3096622f4007801d0d5e00e4367916f0e3646a41a889810e3e40440db82d52ce6216445d80e50a76153425e92ad0bde199454441b78952003c00e81b714110d46254800309ee22f42ac91e10d9e45bc00784b30e3646a4357801d06a21d0416a81b785be06dc0734741801e00e435784a909ee3acc00e967310b222ec05c88390e82285407385ef0a7612f23a0c68d002e51ecc88930686a312a48d484b320220b74018885510fe0d4438fc4a9023a46a238dc68d0952005c09380a7235240444ef826705ba51ec4e84559800613dc45e84e90952005c00781c72156164438d855901651c6e45e81c70966000c20c8a7b093217ec5444559824e029c2ac46cf8482085c00184f7096622f427484a9002e003c1ee86cf10aa21fc8d482b50166596c08581252022416c16e92528d9f0f7412084a9000613dc45e84e92352085c254801728520ad4b2d90108967000c38f84f10d9e12cc25387411d4a1c6a3a0c75b09651c7e25386cf095212cc750871b907209ae13580028d9f000c27b84eb096612a43ad8eb3107209ae13585fb159515662549011002e50fc0ec90aa8aaf22f415885588967155c00184d30966156627488bd002e50fc00780b300061a3425393d90ae616ec48a4557800622f42ab82b109a7129c2694557800612ce25484a709661224c9844d389a613ac278921e89a712a4253920d09ee48ea259c4a9094e648224cc4a7095a5272135c5e9000504463548fc680a3129c02884eb09e24762028c4a9094e478427b91d4800709ac00188bd00a20abc89a81110966019424c826b00060144493826d094e486492a821f10a24a4407b875124b112ce13588bd00060144154917c893346f4135c75b00a1087e16f967280a3249c088800304da22f4253821f04d6483c83092470d4e12643a9924923661b3c37f855906224e044118741125a45cc259931f054a0a848f38051225909ae10f89270222129c27690532422467426984a7022213b400188bd0d96087c829892724221c6c88f871f0aae459c15291d7095209b42748017001e215411093471f5e428c417868d002e06ec1354557800609b4253919d0616155c1ad471f822213b425388bd0006087c829892724221c6c88f82df23391c6e365826d054246748b3835b10c2134e49793810fa2484a1e3c6650c65087e00784e9002e22f409280b1124e0444001826d094e00741e3853b0ace042418184d309da4674908869f0fa21d74909871b054a0a848eb911f05be1c7c49488131102087c1fa834a8e37484c37f869f0d960c0c240826d22ce0cac032824f0866217c96189230e361f6440147d18ea64862269c01d002e22f409281090222134c36786d724920c9c8b944d3924e007400b88bd024a0f1c08484d30ea6493a269c4a7241e491c35391b30606120429d800f09d222f4088800304da49243a084d30fa264fc8b992d7049e217c49193bb288e406a3e8d2470d4e44b44ac87d12ce51d0692386ff04da208c3a09173125a0a8449189590e3d0f1e27488bd024a0f1c24c88390ae9208e3678822927f29c42588a7a924f1d5c3ac8499a49e044427684a724310f1e25484a726823afa088c4a9094e481445e8003022245b4154922b0542448c3578039234e0a948ef826d001e007449383c7205e2444028900f05aa12621e3c4a9246a12a445e84a7240a000c088916d054a477c8d382a122460aa491584e904da249c42a89250d5e3ac43a98759107248bc91682df078d249e0858127201e12241ddc2dd2c4a40ba088c4a9000609b445e84e9002e003c0889123127e477c15891a724561b3449380b1024a049c82c900f07760d6a493c4a9234e129c902826d0382437403092350ea61d649178927245924fe25481110006469c1ee84a922460904253920504da0ad424486af00721d443ab922f245a0c3416f8fd300a11266073854f24590d26b16834887774a4c81741118952000c45e82af2456469c15591df04da13a408884a92456469c8ef8685001e0eec82c8499047e12a48ef91a709123ac491a8839002e007408497bb130207e454444998952477c8d3922b0912129c90286a31d620b5491a87530eb220e4917922d061a0d2c43e8923078f1c7c29d8574822304941dd9058800713a434686850dfa24fc0018001001e005c27488bd01661a3434284a729e227841e3920f22ce09ec08843c7917a003c00b84e901662784092965b00060004342868d29e224fc05a823d06d6063c085849d09da45cc80d90610412019436b83c704ee479c0e084990726438492590af0b2a64aa1e3c3c720c1278600780030002005c342868d095253c449f88bd09d202cc085922b22da09ec366965b024a403c1e39058927f12a4253893f13e6469a001c4e90d1a1a1425489e100061bf491540038952) (ReplayFast.packedGroup 6 0x633c20a860703a61c7e0c28acb14ca05143d183ed213918361368017001e1c7cbc180ae811b02344e38147148e2784306871f13e627e238fc5710de62a72306c141094e023438f88bd0b761dc449189f9138e100c0a38a4712b22b5445b860c917b02344e38147148e003c00b88bd124602d44ea8a890d1a008434b852915960644a4a8a650f5e063451cc7a321cd248e04689c7124602344f94a21882602e24f9c9c703e65cbc54449e1932a02340f889c68a63000c29848bd811a271c49188bd011a271c3468021002e1a5c56589d515125254532818d0f5e3c6a4eac08d12cb07cc4e3492d880e52e2491c147148d22f604681a5138d21fe11d83a0811b21fc491892d148e02340e6840b082e155c4fc81450ba71274298c5711539127634686850952129c27486f30dfa3e2c90e84ef2471051634686970f55023645e814112462a2404683eb07fe29944fc8185014e073a046c141124607643468685011a073c05480a7153a27e437e86f3024e3fe2046c87f1246076c08585d9031e259434684a9093a1a5c253816f0386061453287af15961e8c8f18f6123b613bc02c802d011a2a74410860715822adc0a285790cbe20242e9853111f124b645e814110fe2a242ec815115820fd425584a7095a24b42ab87d30ca618cc2de86570ee2547cac7439f88c60e7a4dacf5b09ea13ec8ea4959894e12b43c5892f8ca616f2496cad506d61a1434b84a7095a1e443bd8557322618d432085bd158124a6c488994924f1de44404923932a624445ec87f117a248ca4a88bd15aa291c3bd86850d2e1e440a0887f1246103c2f7800f29761174be2823f03b23f3c1ba8ffc92471a3434b8a652f06248c3d587a1117517be34686971246249c05381cf030a29943d587a10bde22ea493cad50d0a003c34b89f9124e52ec427845d148e1e4411e8a150ef60fe4c4c492793f21a3400b869714ca1eac13487a107da22ec8b095c9048628a2491cad50d1a1a1400b800f0d2e073420a840f0832291c3c88a6513f209a411e877b122a1eac3d091cf050a3e5a48ad10d21f209e479648bd90fe1a343428017001e1a5c22f87fd2f963c5c5148a65260e53bcad080b913f208f43d581cd04861e848a990fb050a3d0a45dcad50d0a1a5c52387910ef60f948ff40df8956129c39b80df25cd220622692b490ff000c54e887f0ae226540a086850d2e129cc4884151176291a43fc14110fe220245dc151158221862dd88610f2122060018a9d3122075c054899490ff000c54e81410d1a005c0078697003a21fc93e81d3159627e40c28a650f5e09a43d183ed22c207641218fff145251ec071487f8152075a430c4a7095a194c2db4859ad1a53fa42ac4a7095a1de4560815f0b7a20e630f92968e371de438d482f86ba101c1cf47418d261a14007801d105e1d040ec881301d61ce481887d103ea268c38c89cc8fa32b5438c8a148e8320bc007801d10261f4407581f50e823eea417caab03ea26da409c813138e07ccc0b8a88902707ec0fa981713611f4650a800f003a2aac07580d11f751d0606889a28e3f2b040a489c68e371dec51f46cf8f5265922acc9b503ea2a722abc79f159514260fc896889a702ac29544998a7a16540f043c7a67a19aa1ddc3ff31dd06de2b683bb036e1d6c18343bb8d0a000c3258a930c9e2a843bc86970f1e19345488625001e007441c8573130e0394066903286a30abc11e43498c9e1f4c25584ad078d0cce1998119023e3fb2199cf51023a3bea0dbc56d000615cc4c381b703ee29b2135c0b31e3d06de0db80b9036e09ac248843b107109ae21a8838836f15b4001868d0d0a005c00781b70832105420789e3047a09a4332847b3272623454c81bd1e76177c24c8a92836f000c34680170d2e26d40db8573130e09ac4f18083066652541348a570f561e847c593671ea90cce00189b504d6278c0418685001e08f41998003136a1a1434b841f0bf211dc54995d10f221422135c003136a008400784131472058c0a3849931462a4c2fc877f216106de00b800f0162014609296a0800709ac0db80030aae4de2001c00300a213ac25384f104d63a9441c84d2843f17ec2ff89c6836f01442598933150106d68d5910305c63f9a028c8bd00a213a4342868d0dfa0aa4157826d0ea21d5c3ad81b50966000c25484a7224264c4c8f92412cb20b7c10f830d1fa506d602884a9094e1d6c90640518966129c25481b51d4201440db8a89107248320dbc5fb000501460da84a9094e003c2748017117a000c25981b7016202cc903841900a106de25384a9240e3a84274868d0d0a005c0078125024e466c8289003036e02d41a4911d047a53c48b2827b0616277cae489d48693129c254919b0d1a005c143902f05ba277c42889d1252211749e994bb04d245920dbc4a9094e049c801919b0216481c13681b7077644720dbc4a70952481c15580518f8e01420dac4b3000622f427486850952005c00784f7036e02c405a810b024a049c13691a920b640441a8916f06160d2489282ab23c206d44d889a728f65eec11f434985ba0d24a144351895240448d482a50542478489281b505ba26c44d1845d092210e417b41b78952000c27b8eb30d1a1a1400b800f0ab247840db826d23520a0c13b912529e245ba0dbc4a9000613dc75984b3117a1a343428017001e)))) (q (q (ReplayFast.packedGroup 6 0x155c0fd800f003a03ac25484a714e228240fc80d11c1240248154987868608647e146c79ede26ec7bc44ab8cce07e4255856b0aca1b1c4c349c78d4600e4143883489571d34255856b0ea624a4c0b97c49173040c45c492b820607b23dec7bd125649a43dc91f292571ed43e192028f7b480493d87bd24cd1c6e38d892a937713b47c644ab8956129cc8e4995839616f24b2c9d113ce1fb44fe4933930207c44d8492983f207ec4c0491d8f42297245ec00105f121fe71d8fe090ab0004220843505f120ae79d9641317d1f46540893314d91d7e25484a724163ddc27d92388e3f13442ad461589d2185400146c78c16000a2abc4650fd21cbcc4198a28a6317f42f889ba896719aca9889048933179454043998c7618e4556428fa2864744137918a82cb129c25681458ca216f206fc3c90171023604680df151102360468ad508de059494d8949250a1c7a046c145148e07cc4e388bd08de05940468acb0c86255a0b2c16515aa05145238965001e008400e8017090662444ca856b2f32191c298844b08c61f4c3b8808d0d261a343428697094e11bc56587a92ad21e7c4ad884303c2032406896e90e5e5dc4c7982fd2e4a016c560860b0c3e10e44fc91c9093202a4b8a828e82cb25941cc8489028a291c24184b302ca155cc488531132905963b8808d0d1a1a1454e81650ebe0e8436382af0df91d7e3468685082e1bf2363c4a9094e424c84a84ef1e1105960af8164896712240a28a47011a12a425384b3153a000c3af86c70396134a363c08d0ebe12a425386c7082e27e437990ab1e1a13bc85246c78952129c363475f800612a425381cd0392424c84b84ed212912ce25484a70aae14ac05480ad132a0d1c4fc4399890612a425384b312ca0e642ab852b015224a22abc60702c90e664b284b30ee22a741cc875f0aae26523afc003028a291c34284a9001e129c14881cd0392029c43f4399890624a40a28a4708c22a740018145148e02342548017094e0a440e681c9014e0e64843835d2dc912ce2598771028a291c25384ad03e6271c3bc8ac10ca2057c2de455789066242259c48312521f640078021003a005cbcc84b30fa21c343b88145148e1a343428779158207cc4e3853102be181cb5786fc8967003c010801d002e5e64322844d0ee2051452387df12aa22bc0f989c710aa299423583eb091505160a28ad50ef6120cc488995028a2b54324808d07ea4a6cab1894f084e222c40a88810aae12ca0a2c1f3138e120cc488995088e0dac046868d09521a5c25383f5028a195c56587a90f3e2434ac7895b12ba22244708815136a2b0425987710ebe247441581cb0c0e3d848ed985123c512ce1fa8447011a0e143e687cb0bb21bbc14384b313f126d632189598efe4aa20a2c7d306d60234010800f252e4ab40a286531582628c0b5877f0aae430a3f4c4650e5e1fa2497c4652a95248e10c834121fd22f6560815f12b11c7eab48aca89a726d4c7d8f5c896712a425384b309a62a72363c9b5212d1836182889c8ba75ae4a7641658ef22b0206fc71f08ba183406f86850952008400784a702ca05ac0b181c70396106400188bb047a2a7436385710a561d5c9ca41658e3e18340b28a2901be291c046868d002e22f4532930706aa174c20c88bb13f21d7c1219084917b291c046868d0d0a005c007840d13f208f4133875f1176423c842826f20f922ee34286970f221e5445bc653105f1ff439795d28ba71c7c409860d07ba037c523808d0ba51c7e30683dd02ca28a406f8a4708a20234010800f142a0b0438f8419081a058c532835508e21d7c93547af85ba07823afc4a7095a1dc43bd877f15aa24bc560471f8d0a003c11f8a151452291c046868d0042005c4fc826704320cd487790750486058c2078a648c1b1834ad38ad48c1b037c523864902ca28a496e8949250a1d7a0b2c16501be291c04686850042003c34b860d15aa1e443bd92b9218a253c0b1888b2abe2854ae694ef13f118360b2953e8bdf1cbcb4f41658d0a003c06f8165047a27e45238451011a1ff456a86490ef64ae44a7895311162064ae681e1142a03249af45d3aac61ff456a416581be059406f8a4714ca0d5423c868d0d2e1eac1f287a10ba610644e398191595174e248845f1175059623c8685001e103412a849128f610cc11f832b0e9e0ad206fc45b01be27e4209938901be27e451080df13f217bc209868d002e525498389f3014e1d6c15d40df8ba62b04136808d0d1a008400b800f0bde18344e381650bf2037c2038a6504d21c7c51482430c1e420a38fc021002e11e4081818d03cd037e30689c7080609b422d808d0d1a005c06f8a6504d2420412193891451037e04684a72126388422d8685001e1a5c1ae8477105e4dcc579839b27820bb417780df1f66426429e8aaa8c1b116ca5d826d002e1a34ae482671452105434b8a6504861eac1f687a122c117be22d899503e2271c20a97328ba702342f785d3132a07c44e3841502be1c7c0e745d38bde116c23d8491080e2994136868d0d2e1eac3d085d28bdf09b400b800f0c1a2a7405a80b30006057c4ac85ee8c1b183445b80a9138e1a3401080170d2e22f42948acb292a29940c687af02e628e245ed495117a116c25384ad08f607ac30f84910b6a0e5c2db48bd81520084b9e48b784da023400b800f015e) (q (ReplayFast.packedGroup 6 0x3092135c5e704d5142600186bd0e0512a66cf85df1b3509ae6c18d870bc22f820dbc47f030a102ca3f408d8f3e57b2001c00304d606dc494808c836f06dc4c5826b93fa07ec0dbc26b0ae206da135c00314da06dc135868d09521a5c54087a90f3e1f44922875b24721d7c37980a713bd12b6081960e89331e7c1a4c6610af218dc3358903250a239c3f8894d0b9d06de001826b125202340db954106921814540891d09322a3c53d92cd2a4509ae256826b000607dc49944ad84d6000c4c081f312d1129e0818481260512762e68ee68733120446e426b8ae602340018740847711640f0402192c2234c00ec5e50cd5005e82598672399003e23c92d68007007422e89f9011a1a343428017001e1a5c010823b00060e6424e87ab260e11ec96192c1123a22ec11e826b03f226743bd8974893b0084c88801c8733008400e845d07321a3400b847925ae1274a5d8268893b0074010828b88ba575a001c021003a11741cc868d2976000c23c82c92bae5b72001c9f9011a1a3434b801d08ba0084a5d87ab04761a1400b800f094e12b4983847b25861244960891d047a22ec001861f04d61c6c4ca85b484d7007416a8483073212a49219275231245048e7826f10b9000e3468685094e07acc469715037a000c2b885bb13c61bf4415423b804200743fe87e92b4222ea010c0210a11087e1e395868043008413589f9011a08ec00e845d0ae21d6431e865d0ab2000c10f89b10cd6240c94289b9134d00864fc823b003a22ec2b885590c2a27e40468021001e058c145847b011a1974010800f02c614c425384ad0b7a187c49583c7134d0a2e25384ad0c6a16f4c73426b93f2204c00e423b803a27e43fe8812803b08ec00e8508847727e4046865d0ae215ac00e847b2d22156400185d903ea26dc4d187ed1399059699b816505060a1c137915a82cb2784138828a803b213c3468697003a1ea44b2401d8d1a1a5c00e87a91419007648e868d0d2e1ecc0078685109e08ec24e89f9011a005c00e81650a2616a430386fd04d516a60fc8979131e0fb42f291ea8a2707e44b64165811a16a40b2860b0a4a148c78f89db13de561c99e95a482cb144c48e868d0d2e1ecc2d48399095247ac92b913322f648cc13889eb13e2276c4f795870aaa18dcc2d401d923a1a3434b87b3001e1a14427823b093a005c00e84151452042451881653146218451a925a90c3105424e800f0d0a213c11d868d0d2e1ecc48e8a29003a005c0848a3102ca628c4fc818f095207340e2860b1e2613a44308a35af961c6a430c4a9002e129c00e8f97244e490c8a09189005a09cc9fb4165803a005c084841513f21a1434b88610396181c2ba97cb02c921862c384a9002e129c00e8003226645ec919921710c21abc0e380791f0222cc13994189463105423d89f9011a1a1434b85d90a2621840de81eb0c3e5f3cbe5879090c31a1434b84a710c128a623d818f13f2023400784a7095a52140f681c529c606f430f85b71452144e2f885129453000c1cc84a9094e495c7c090672466485c016811310752836207818507ad259623d868d002e09a420781851441213e23d8419093a27e404692830922117c427899d12ea263c3bd865910c71794977484f93f207e40464693a5ba1794aa4449d8d0a003c24e80a729de10643ad82bd0d26572411f4693893a1064053868d0d0a005c00782bd057608fc4279306893b15ac2b8849d024a5fec34980030386521224ed7fb0d0a1a342b886fd13f2023432e856b0d26000c2ec89650d1a1a5c3d486850952129c379849d123a213c207879131fe3e243dc8f5c8d271a4c34287390d1a1a5c3d48a0d10c62a62284c9f9011a14244fc81f5011926e623d83990d1a040c1979485065a10cc8c18490934f07d44dc9537134d2886bff94ba91b714b423a873f01e2236a50ac4ed106928365488a0d0e322a8245ec441117928260ec90be927f4b24ace4399873202342b3893e82cb1e440b2493f927e0e6404689f9900206dc338866d255a10ec21a849693ab0a1413782871e7924fe1cc808d001e00744ea8a7113f203944c080cd126606dc3468697094e18143048a810f5224fc3cf900a93ab27e44ea49fd8ae602324fcc399011a1a4c34694f50e8d27ce00082f693cf43c487f82791e4527868a38275231d27561cc808d131707dc1a481b70bb226740f989690c0a55044c7898b12f219843bc83eb2a8d24fe49f8a6c93a3103ca3d49b18d0a1a5cb468225082653fc255d67507351266237847314a10e6632e8399095618f44d8866b03f612624d8c73b1206241494288d70fee1fc42378a71150229d429696850ab524b622d94a687330e6422d89d08aaf116c4964531894e14c21ccc3990aae1d060fa81fb1361155e1cc8753095602e42ab841f13a2117c3a049d18ea61a4c34695110e8d1d0605c86670042003c217938f0e8114c62ec85bb0a61155e3338021001e11dcb4881630e810e663a687510ea60e642ab99192ba6194cc5149bba22244ec13d90fc8aaf1a1434b8791001e02e420c823d0d1a103c3d58483094e155c4e889bb14d12746253877b146226ee3d081f900b648a48e99269327a45122abc68d0d2e1eac48e927a87331d443a984ab0e761a1434b855707321e440fd8a35151e197496e877b1292254c933928511a61fc43dd866a8aaf) (ReplayFast.packedGroup 6 0x3af404c8ed302ea0434719817d1d5e1abc1108ec909d6523c4599351000a39e403293fb26da3b9a002c005006e3af404c8ed302ea0884764810d1c660004731817d1d5e1abc275948f11664d441168de50b2218bc31285b72672507c725849d1b3108b60008e6304e6504c73c88071dcd08860ba80011cc608846f282851d19088604c8ed3000a05f40ba810d04da000473186250c5e0734746826f1cf21b7c9ec85bd0c2105f60ba826d01323b4c0008e6302fa4f6c36f822082fb000c01b8ebd01323b4c0ba826d000a1ad4a448ee70da6043471980011cc61f5c3ea8ec90b8609341168a95118a1a6c41e86df1cf209cc0328de5008219a472583b302f909367648175006e3af40008e63049a088673c826f1d1905d604c8ed326da3b9c255817501323b4c01b8ebd000a088472583ad1d9212e415382b11cf23794ca193cb28b638ca25cc005006e3af404c8ed302ea12ac7738221075a3b2421d843f0f4230dc1ed86df27b6650c0e693c90ae6184a1d6ce4b1dce10ec21f84f3049a379473c83db05620ecc61b422182ea026476980371d7a001499c8e790f42500c42f931f075a3b2427982211bc90eb60ba80991da600dc75e8005038a184c1d699430ae64f221d6c00500020eb473144ab81323b4c9b69964875b50f4a2d8ee50d5a38ca0bac175075a39e42029964875b02647698175075a3b8436c87d50d9d0eb61d6873b0482110421d8e8d06564eb21d6c0030e76090404c8ed30fae11043ea843b1d1a0cac1868a1f2ea90a2639f8c46845b4dfc26e8e7900c64ce4725417581323b4c01b8ebd000a312c1538e791d1a01949bf88c910ce03dc3a88ee0813302647648175000a201c73c80371d7a0a2477080991d9213c40008e630d4a08b2144c0991d9265640ba422da7a23a3204cc0050f020a2401b8ebd0d9600047318ee7045a379427a80991c960eb448b4099845a379404c8ee7051212ac73c80371d7a13d4cbe84f50002398c36587a32c860eb6463891f075912d63d08c78895700dc75e8005078a3a3427a86cb0002398c1d684f50002398c02c93451c0600ac48d891f263e2094488808f05aa0b7c0858edb2d8e153cb9a44938f4230d2116cee705120014220843b039a124c034822d054a0f140ffc1ff016d08b601b8ebd1cf201940348005039a000473186a51d1a12ac2c98ee1045a02543a68614845b1bbc11644ab806e3af437784ed045a3aba249cee7006e3af40008e63088210d421d843f1c9617342498e7907b624c41d984ed1d5e58ec74682f91db60b7c63e4493806e3af400282a500d6312c05a84ed00823aba144c0011cc60a1c746422da6ae38b204cc0050c5610ecb8a4037806e3b2404c84e11c950266315843b02de07aa04ac1272ea100de01b8ee7087610fc04a8eaf0132392c2e393eb1cf20f6c1d98d4709ee13e476984e31bc9026601b8ee70f76531c7694095806e025436e809882eb1eec773409981323b9a04ac0371dce025404cc7bb1da502563eb87d50d6a4e1c98940378c5610ec27281ea800b001474f803732363b9c3dc87bf1dca12ac76440379d3e00043ea84350fa610fc769822d0f8605d47648ee50f564b5433f8098800b00dc00293eb1d79001600180370422001474f80011cc61f5c22087d5086a10fc04a8ed30dbe1a6c35986b50d62638477299431db63a3417c837705be31b204ac0370faa10ec21f809528a20f5204ac037079e05d201bc3a71d3e000473180051bca0a24015843b087e39e41e983d109ca3af4a01885f10ca4c7c41294c52c123b947648095044651e43528ed2800b3a7c0008e63088210ec21f8e8d05060014033806b00da01a470b83291cf23af472583d106160ea425a8ee70b9a330a002ce9f000a00dc25c84930002398c7468283086a18943e9843f0c5e12ac772839d0c6e508c1549441186216f49ae46378faa10ec21f932d07a512ae00087d5086a1f4c21f84aa8973000473187d50fa60dac1bb97d91dc9124e01b8005000210d43ea87d3087e124c255c6b309565f62249d91b1dce3a7c3dc8ee4806f3a7c0028095006d02669dc85af073502560008e630fa60dac1bb83751dca524c71940379da6001401b93df1d7a1b2c0008e630d4a3a7c7468283012a4d5c757803909da026411140959da63a7c3e18ee4800b001473c8ec9069e3a7c6098094849b000c10887d70faa13c42758ed31d5e1b7c35a869a800b3b240008e631d3e3a3414180051c96093475e94a927ea217c98f8220849b10ec21f824107a212e472582411d9200047318e9f1d1a0a0c77385c726320ad4a6640059d923a7c00284e50129001674f8e8d1d92001442f931f048200047318283086a10ec24984411d7a0934cac8ee106560c341108489199108860008e6309e213ac7698eaf01f258ec70182211db512d600087d518325d2c9d3424d9d923a7c04ac7bf1dcd00160008e6305061f5c0028ebd00ca4e2c07b809506063b8466c8ee6800b0004731828309ca3b9c36a83ab096a09340028ee0821b0004731810d1d3e0a0c746410d9d1a09b40008e63050a09bc6f2810d1cf118567578edb0002398c2208631086a189470182ff0aa60b8cc5e45e79b3a553c68d45a980060bf417c80c1261d156622c80d12b6114c621e84330735037600180d701b9144e2898b8d07ea2e22289c3fb0802))) (q (ReplayFast.packedGroup 6 0x16fc05a8e4125824fac737976700b900ce0008e591d2a3a0c14187d5087610fc9f580331cde3a5421d843f1da20f4cb1940938002396474a8e83050610d421f8ddb057a00ac049839d1d9e0ddca628c2710a24a4407b803727d621fa01bce83000239641168c0f05be0b7401b40f79bb6000472c8e95050639bc02b80f70ea63b32049c0930002396415e8e951d060a0c21a843b026612442448c3a812710ec21f812b27d6024c1e9412b80020af474a942b012639bc76883ab025504ce6ed8eb310fe13cc2a78ebe8257000415e8e591d2a3a0c1418441087609043a98ecd065604ca049c7d5087610fc019c4e50dce0f443d54031800a026401880931d6600cc6ed862b08763a0c1d2988d024a019c0008e59016e0254058826d054a37e400480411cde0b7475286d700ca081a049c0310132001401993fd1bb500ce74180011cb200ac1428033100e3b449f58eb301263afc33b87592752047c765848305be1aa4c9d409380023964142802b023e4daa01bcdf9282a3b2a019ce6f00ae01ec00082b71cb20a1401584410876047c3a9832b1d9a0c34368944f183a17fc75f86772752120c43d40318132001400084b9006600c403d82b7006e1d4c08a844108760cac60e8093051239ca049c00100ae0eb41868e5d268a047c6fe812315ed00de03d84f509f6024c33b87530eb24ea424180371cd608848354037888210ec1958115279a00dc0958e76806f0004220843505f21b340d1830d1dbe3974270802b023e4adc01b41a380ae047c43d409389ea13f408a80011cae39b47588057023e16cc761965505be1d6476040318062001404c84b9006616cc9fe844108760cac08a8001086a373c15b8ddf061a1d6417c824d181900c600284b90062124c01981150002110421d8093034613c43a9832b0f02378c73b8e611d8e3b7c0e6822300ca0c3433b965518d2080c42e41a38f023aea049c005097200c424980333296045400084410876024c0d181ff1caa1a9411087530eb20cac75b8eb50dfe0c3450087a10f36617a110c0011caa0b7c3ac8eb483ff12e400284f103fe088433b81cd0c2508860008e5705be0882249c4350eb222f2111c2df044219dc3094221a9ba4d020ffc4ed09e2001425c8033034604543da81ff0cee1d4c9d4848310ba3b742a78ea883ff18c431586250c5e4d0476286bf263624dc71381d92d25068e73584f109da39b4095ce690a9e49ba018c4b9006604540028001088210d4315843b006204ac11081a31c9a07ac0f680690382049404a82f703fe37b2110c001088210d4315843b1caa07ac0f680690382049404a82f71bea07fe16e94d483471e8425c8033022a65f2095cdcf1bae1e7c3d093c2806300040188dcf1b9a378c6eb86a532aa4f44cb44031822a000409581a300621a94351869f1ca658ec72d41a380021f54315843b1c9a07ac03481c1079202549688ded1f2239ca018c0010c6218ac312862f00624fa4caa93d10dc23972018c7d50c5610ec01881eb00d207041e4809525a237d47c88eb6806318ac21d995527a21a3c37081eb03da01a40e08125044602c46fe800930ea00c2095c0011cee398475d80650d4a164c3a98ede822b0004143827b1c9900ce25c880703fe4fac0198de30126201c6f180011b9a18ac21d81eb03da0f148668ddf1f22371408a8221282a375208ac001088210d417c824d0969024e08a8dd680674fac0ff88070066124c00284b9086a047c049812b25864ea42b98b6282570014403843b0c5607ac1e280930972047c09586770eb2068c29f87a1179914fe315843b03da0004220843505f212d40ba812303ea2d920d1c0011cc2068c75d412b9a8e2fa43d081b31d8d024e21a843b0c5607ac1e281ed0972047c2498005013207fc1ee80010882024c09593a90c26104c3ac82f90a7e048cc71817527ae325229fcb3116826454571412b900215cc9a64093886a10ec31581eb078a07b486684b9023e124c00281ff0c2a201c00084410fa6063c96181c501264ea409588250ace1d642b986c9123e2d7417c8b67161a2d7ca2a86f50e2e14b429f4493897207fc315843b09260f140f544938c2a201c315843b2856124c08f803303da2bdc08195ce806713f427a8e3b1d623aec2a78032892750ac30a88071bc6375c24981159c7613c46ec854f022918560008287052637320ffc62b087607ac03582a5088210ec0ff44b98132001425c86151cc907fe1e281c103fd185640386851d161eec74044b98002090425c82b70c6e12e46e8802b00ae09d4366861507ba18ac21d86851d0213f40d981eb01222e3c3dd816f037a530470f46858c5610ec33b97150c2512e625c862b087607b40338125012a02c46f7803d03b2387a31bc0011c9d185600086a51c9d153e3ea87d30d7e658225cc43b0c566232255c28704de39ba24ec6250c5e50ca1d6c6310c561894317830b264509360008dcd05be37720bac001049a05d472d424d85be0b746fd422d8002110421a82f7282a22f2111c003007610fc317812101825aec05842219bbe00046e6828700721a8c3eb87d30d9251544e3891b0a764bd498f80792ce6088c16a87390d721dfc6f0417d8d4e00e416f962282eb0b846f5403784de391401b8e42821b00047328e4f04e6374204cc75b000900de18682df181900160008e63006e) (q (ReplayFast.packedGroup 6 0x1a1c34c87552fb2052c053964c8297003400f820f02c61a940a589a903ea4de452146a5841e069c4d4837506f244f21bbc9e706673d1c13991468297426485d837720f5043e108820f2ced00e6006801b0216038c1088015003e083c432803906663fb4884914f021e411c35291a10d5e219c8df86cd04ea1b4cc108419271e02c4368908d09d2052a433c00d0a4e5c3c15888358eb602e2352c00d002a146ca7380b1083202e43ad98208073003400d810b01c66344352810f0a761a3c1088213002a083c00d87570e9a15242b2832b26260424820903f206e40e482286d709da1abc01c827510691a9629d868f042200541078fc31faa1d5c2a485651fd63f9498986a50d9a09d401c8a151fcd219695f845b10ca003400d810b01c6047408b886731a21a3c1088213002a083c00d87570e9a15242b2832b262604247cf8fa51f463e747d08fa90d4a5882433c11d10ce084408e8fdf04260cac816830d03f22892433c75320612196006801b0216038c1088213002a219c432811d022e3e9c2a0832b0211219e2b398d090cb1a1c34c8791001a006c08580e31fda471c065878090c3084c10a845d0885217e521877b15a121764cc877b12e51cde39b846531d91ece108820f31ae1eca42dc28504de3d02427c1f503e62a1241ec45d001a084c107801b2ce263b2415c1f312f9209e33280150036505c0f584810211204e0f8880783ee26b23ebc16f2fd91f4605398c68f731a3c00a856d26251b3e3d386ce8f673c7c4eb45a58b4a432c891479b8a5a2e7a3c1c48114551e06501877b142d1d7e4d4877b13911d06501814713411c864eb871b8ef627ea38bc74906551c0e524877f15851b663bc8a3c8dab06143d483da8da7032c4e746d181962682367c35530751ace051822705651ab63d08b4a8d5324d47b2432f865e5ebc17f469b856a05944e742898002110445e82f70e960a2234bc011000e0392346c47b2ba1142600880070a111a16268950e8c2b12049d945618cbe13442b045bf8902040c0f345b3888e642a2c9c33726a9153e06495388a7f1dfc4ab45098cca0d3c07f81e88933176c24c44dbae7a002c40244b5859212d225cc2c9260612d619492bd0a120bda24ec66511f9124e39f953a85e7118c3f542ef85de0bcc221409d814a027401140038182010c001414b806a1bd49f2891b0296536203cc6af0b2201e2045c0732629009e02980270115061e0c0818701b9000e0019286887f000cc6943ad800663621d5c0032dcd0ea600198a0874b000cb75435180065e9a1a7c00328b10bfe00196ec8573000ca59428980065542126c0032d2d08b600195928447000cb3d422180065ab2103c003260907fe00187208377000cb0941a38006560a0bec003272105d6001937a82d3000c3c1413380061a6a011c003004500ce01f835080634a7c5eb81f1169d0016002803110b600ca095c00309b60104a58411b8c82565a049c041098d01b6a5a83d504c501763d289488067017401980310faa514444d405d80661bbc01880050002110421a843f0236017415c806d025604cc04981751b9a37646f084f71baa1afc98d8759126e0e6c6e48ddd1b8a0bfc0b441758002110431884350c56189421f862f09fa13ec72b8ec51d461afc98d8759126e0e6c7138ec105fe5a4c0b4c37505c6303a099ce9309fa374a095cdcf09fa39b2049c001087e10d43b8839d0dde0ae408d843b012637346ec837709e204cc6eb84e507a2372c1d48c228127000421f84350ee20e7408d84fd09ea395c758802b02ea5314095885109ca4a449b78e3e80db00cc018800100ba1f4c0028435087e226c71a806d26360e6c9db406d800201b43e38e811cae39b475186cd02fa1d640b4406d80023a4c7288e7b1ba6399c74786cd00ae59e40be8e990e9605a202ec031000200cc37782b500ba0d3c2df8069087610d4248811b037601b404984890f8e3a02036c001087e10d41cd843b0c4a1f4c3178c33184a0f4c0d1806c837710d4000843f00620e6c21d8491006607fc0dd8c2483ff0fac049ce931cf613dc049804129ce15ac24e405d887600c400080330dde0ad408d862b00ba00c40008435087e0e6c61381bb80da1f5431287d30c5e1e443c986bf0b6d068e3c993b70b6d05d674983771d8904ae21f843b07a63a4c736812b1d8d04ce6f180011b9a374c21d843f1b9e0f4c095c2712c6503de00198c72ea90266347990480670264019409389123a3a036c00100da394472f83791c3501b69b0837706f6388201bc00102ea393c6f782e31d0900ce0188005012600cc01b806d000638a4000843f086a0e6cc108e831d2a18ac21d84910912069c5df81d9014e028c6fc8b2f022e3844060945903d501b6049800100660ad4315843b1e5210ec01e806b0c56507405840378002396474a809306d60dd4714803d0c5610ec0f581bb0f2d00ce04980011cb23a5474182830c5610ec01b8ea5006601b4613837500ba38a2036c093000210d4315843b087e0e6c02ec5bf03d500de0008e591d2a3a0c1418435087e01748bb803680bb000472c837706ea3b3c98d8e28806700cc7598435087613ac4138ebe8067024c0008e591d2a3a0c1418435087610fc036803306ea38a42df8e4127d6124473783d100b901b603680011cb23a547418283086a10ec21f839b007a) (ReplayFast.packedGroup 6 0x123c01c86950d1e1a1c34c81cd0f221c0c35285bb0db2146c21f47038d0e1a643c8800d041e006c2b4c569024e038a36cc14b08320dc400a856b29cd123e1098215091e116c221448f8296084c10a84430d0e1a6424787910f020a3c4e784191342231c0f8857312dd1a6e006801f038e058a147c211041e0a3a0a5c4910296116c5018a170db20844107869a8db30844109821501724de43a78a1125720cac4a4865d13fe4a1423a95870fea57bc502414b89220844107814b106a0592357c1f515a1052e1b8803904220854222845b01721abc36c814b13ad1b6634c98212fb2084410993790e9e0cac36c8a4303f225cc05388668db30034107801b0db21f44071856910ba07e442f46d9801a007c0b186d910be270c1fd814721351b660fa865d042208543af89a525360b0423a894927364a144d595ef0fe91abe4fd937915a207e40fa8999014e27222b4c56905c60b8488645699f9e0b7c7f8437180720dc436c8569017109ce108820f1faa3bbc1398fc28ad3116c35787030d0e084434c820f0f2215a44e791d105be450a381c211041e1e04390977b05be3cc413c90fc8d5f1a1c006801f0d32083c087938f0f221abc3c0875f0e0641fc16f90908e071c0c16f81a51e611c0e0d28f568d5f083c8e891430d5e431236cc371092d1abe16f874086e300e410982150886123cc6383710d5e27ec4e7871913ca159c0fc89f48d5f0844107875b02c90dc6247845b04221a64107837102ca5f6410782110ad20594c63868f0d0e1bf42b8885c8d4b1c0c3bd86d886e3123cc63845b042208544eb89fb02974de44fa92b90cba25240fa9285133e5404b4789d880734afc22d803902960dc424798c70d5e631c1ba87170d1e084434c82150d490dd6108820f06ea059238bc211041e1ecc4eb83758eaa3caa1b8c45b088a084410780b906ea043c20783711406275c38d977b0422084c13789d5050a0cd479f871714311c6e51789d70d1e08441098699041e1ebc19a885b14310dc605c840f021e0dc438d878104321a3c10882130d32083c3bd8a670f5e0cd4515885b8656216c3d587a11e5d216e108820f04f20a4c87a874921ed1ebe108820f2ef50dc634386990f22043c108820f06e2273c2b4c91510b645441398f5286e31a1c34c87910172103c087837113f6276432487e112924a14a8189e886eb0dd405c8569081a007c00a818d327115a622d868701721a3c2b487af0ada1bf23d7c211041e1ebc432c9d52ae115a64eb89fb139e25ac2b4899e8f5f116c34386990f22007c0068163041e1ebc4eb89fb133e051c3bd907c8f5f116c34386990f22007c00681630422083c45e891510ba1d7c0a387ae86eb007c006845b02c6084410788c706ea0adc4328a43138623144fa48658422083c15b886510fe219a369c10306510dd605c83dd08b6111434386990f220dd420688bb0da607d4108820f1f3247449389143231600aca27874924ed22ee52189c310be2b4453081470c920d54a9a437581721a64343845b0f22231c22d837510ca22ec3d7897291771b4c1b8486583ea267a1b8c211041e0dc2369c1f50ebd0dd6108820f1486217c4fa8371843224520a5d2bf0072116c222868f0d0e052c1b882b12cc10dc695f845b007211140a5848f06ea0dc443286d31175231e50881f5134122ee50b89cf0d0e0844006801f0d321e443bd88bb0152058c3a09085211e09ec85b48bb939e282c37992668da70f7434a868f0d0e1a643c886d30152071c0e081cd2fe221fc4fd89d90c920d543bd87e1129e222caec89ed0b7610fca24862703d51b4e34386990f220844006801f041e058c45d88c7133e1d7c10c86d32219231e46289fb13ea15a60a386490ef615642b489e4918b08640a388bd8422083c83a907304f641e245dc1f5133e21fe10c887b8422083c4dd486783ea26a2432c45b13ae123c3d780a9039a28dc3798573148617ec92747af88b6123c34a868f0d0e26a40fa8a4329ea15a451d8a190e8e1ce439f926c86e34afc22d8039088a052c247837507ba003400f80a7081a4e3c1b889a903ea014452143718d0e1a643c892bf088a1a54107886506e2219c3af87af028e1ce483d4867841e450a432ca170e82281432483550ef654d21b8c6950d0e003400d83710ebe0dec84882dd0f5e1ce40758fb48f5f07d42b4885e86e31a1c34c8791257e11141b891c70ad663421b8c6870d321e44108821305ae0b748198121065243141b88147139226ac4d281db08e22294bb243758d0e003400f8699041e006c071897312de0dd43d78419271e259c3c8885d028e3edc83e82dd211d1ebe4b9868704221a64107896b04321e4442e91110da744dc13d90f886eb25cc3438699041e0ac43c8896b043221748a1414b801a006c05c814b01c625cc1ba896b07f21aba1bac9992aaa254c40c864912de25cc34c820f30421d54bec86d110ba0dd2368d11723220b747fd414b8172003400f8699041e052c3579821014e1d54bec816323ea445c8c890990e820dec16e89a91ff607d409096a114851abe05c86af0422083c0b28755222e457413791908d5f02e4343821104261a644eb89fb0f221dec8af919523ea1d2c19591f9061a274a0a5c68f04221a6410a820f029660840b289d70d4b0f944ec87a907a50dd68e3913d06ea1eba0a5c0b90d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c003818c826300fc098493381aa068c10397e6897311f4164832904be1f4c23284b92fd2068a25cc4650fa611f4164932f097124c633098fc905707c441542ef80020bba2acc6470ab124ae0a889b4925313cc49a472787c6645235bc45d293d09fe231827e857310e415c40338d6e00ca299c7270a6510b622a842c923b5d8c957424dad4a093248dc47130fd245e2f4960c922b1984a89491182b65c0247ec6bb2d5123761f79506919b1164aec436d884a0db2463c65f2e1122f622b88cc90ff11d4b95486188ea4a2a1c6c0010719110620b971e8573110415c478388ee5a42306c5810b6d0a263c187210c1a1e0c144845d08c2201c3d9814b0b1e218c1018099104e550453e816f149a0f94430486392fa02640fd89908f6712ac409814b013225f2100c20112fa4e7c5424289b1da1cc4109820f05ee003400d80e5021a052c403410d801a007c086951108f20a243d9410d821a26940fa8a250db32004c0b410db1da084c10782f7001a006c39880e5021a1b644e94807943a07ec04c8a248c1b1e0c46388bd10fe1a1c108869911ba12ac3908807090a121c19d81fb11762b443e884170822163c3c8885f14c24ae48c583550c1a2522403c7830e4221fc46e8a851516201c230858f14e629f43bd865b10c5201ec76870d100d1c86232872091bb1e0c2b988c7917a0c0c34a868f0422005400d81090e8e21ea45ec87f117a1194230858f100602645458a73118b017495c48bd90fe63b4390870d100602645458807aaaa252494288069177277444dc1fb13e921fe22e98ed08f6593a43dc0e720da0c2c8c348678fa661323c1c037140e219c4e78783067625bc0a589fe90cf00dc503869b006e281c242848710ce27fc4b887d10822105c5018211140a0d5434a868f0d32283c3d587470f4254dc39f918512c60c144524867806e281c0a581f712dd21861aa97ec90bb084443d885d22aa09d48e2485d84de0a1c8c0484f824a505a255c4ab109e26b242dc211041e279c13782851e6920d64308036900f54dc53947b987be0d54c3247218e5e63b238bc7210e2e080ec49810b0406580a2f7c4650bdd1ece23c88608f5f08441078fc31faa09c47f14783b1b60d1c1a18a068f031e7c81a475f8b0a532a3a0c5a102751cde321853f82a214fa390c64f02161f4c34a869900361fec38b81f10cca209c33c85670a7218cc09d8605100d1c6e3a6832c8e2f1c5c109820f08be0bdc01b47178216003400d80e30e6e0392381c1c50841163e2c78a328db3084c10a845d08f6605c22186a5b1da1d540284673943a052cb0143d387ba0f4a2c7c0990b5d09ce0658272869b180cb55409981321a6434787a9042208541a683dd2f1d0dc610a820f0d490d361a681f32a8227221a6c34d03e655044de434d88de112c109820f03e62434ab4895b1296555494d870d03ee55043af896724fe53d44d083371349026604c83dd03e60fac1ff89ab0ad21f444ec409988de0264ab48a592a062aba04cc963115e256c4a5846f03e6112c006820f091602641b895550e1a0d34325858f0c0a1c0c2b98567085e12049ca89708b1f1e844d5434d83ee163a04cc44b08de258c457848b03ee1a6434787a90db202641a6458f8ae61c6a1a6c573104d02664ad894b0d321a3c3d486870422005400f820f031a078c1a69161223609bc2c787030c1218140e181bf0f1e0264c6b83a10e4247fa2c7d2030d0e003434c864b274219cc3c7871b23b647ac8ff87d10b1e27b21a6c1e3003e00540c6834d038a1c5c381471b9332548c4c447178d0e00349d086750ae61ee42b6992d13051c0e332800d0426007c00d83070ae61d4c19796ca8db3257444a895b1296005400f9417276a4ecc0b7818d0db263b4386955514ce1e0c1dc88ff06760c2c52489fb082e413236cc6150ae625c2357c6410ef2177cc8946a58736057cbab469b83e626822d7c1fb148515a60fb89768957213c0fd89c2840312ac0fe8201132112ae4b382031385123e2f687a30f9910fe508833714490c364a595dc8297084410984810da5043e108820f222264a48cc410d814e043a073c73b002e0c44186903c806f11ec01b4039889e0b049cd4037801a006c01c810d000a052c01b85650ae2039a0a5c039086a593a08ac801092d043608686870d3200e43e987910f023b94400820f021a1a1c34c80390fa61e443c08e5f1d12084473a826f139e285c0028a03142218ec32e86fb25ba60844a4840d250a5404502410da50600e421a8491029600e420a8407021a04521b8c7a114cd043601c86990d1e1eac108820f021a0dc473c826f1cc50dc61088213041e1d3c3aa832b06e239747268e61061a1e8450d4371842209bc73b8e710f420b7c502410d84221abc0864115880e04520a5c371029600e21b8c4133041052e0289495086a1f4c3478699042a083c3d589d90f420454768839d07365d5c2d7889a822b276434c868f0f561e8420a899f1dce20040fa89f480a3084410780511d06393c13a8e6480a3084410781150956396201cc0390426085422f844280731a1c34c803906e2052c24792bf08b610fc3c8800d041e006c2b4869b001a00543af86a500a21c6436c80b10ad615cc0fa8aa68db3146c29285ba8d5f003400a80b50ae202ba028c6af03e201444cc443f86e2052c95f845b0d36) (ReplayFast.packedGroup 6 0x2be00681fe813300340dd4051801a068a01bc00d02d1008e0068132803f0034011401b80c2501a00ac52d118d003600f801b006e163c02882010ff6052c136801f006e083c08782110036003400a8051015e55c43aa82130b1e108c93f809904e501460b280370b1e042c00f805108d21fec00d86ef07ba02641594051821e00dc2c7801b003e052c1368211001a00541079571016a059421187fb00a244a41c784610b5e0264138834d0765014601b801b029609b42c7842300a2038c10996b282cb00dc2c7801b0955043e01b858f0761038e01b858f0036052c1368420806f052c108820f02ca1d6c00f401b8296006c1ff80370422052c107810f02ca09b434786872c9a0cca01bc37b003708440a5820f021e059400f81ad003600dc3aa98ec8037038c0d6801b0216083c087801f0d0e1a6410a839b073a05040af87710f1e1ff43fd8a7708d226644ab8a7c835b006c108814b041e043c0b2801f04da1a3c343842f086a20d40d6846108c6281c37e80a906ea15944ce41ad885e10d441a80e39466006c108814b041e043c0b2826d0d1e1a1c37e80a907f20cca00dc10f0036038c41e897c81c7043c00d883d021e006c38b80e308c20dc2071c7171516043c00d82d5051208440a5820f02ca1a6451997d904060fe40d691188037052c006801b006e281c071897d0686032c3d7410f803e1d6c0874273801a006c071814b140e25f41a1827287672a2c3bc8a76821f052c108820f0d2a043cab883b301520dea1d9c14b041e084434a810f2ae207040e684b308161b541d9910504ea452a1d9c4b30816083c0a582110d2a043cab881cd0d4a070436a868f0d320ecc3d5869a8767052c3478699041e09d486483b30f5619ca36ac2110d1e1a648a691b321aa1a941d995a28d4b294c2f48a588d2b163c259840b0d291a6e0a58211041e55c48a9914d039a1eec8a54695949a052c34782110d321eac3d086730d2a470c13a91528d2b19cc0a5821104de0a1c8bf467382960844107910f227209ec87d44b3829612cc2c7c01f029600dc22e86a50b1d16be0a58211041e44348a882752381163e00f848d106914a610c95ae896709b436a841a851f07647f1410f82960d04144410d8caa604200fc28f006e1174c7682d51186052c1368211001a0054107828910ba043cbbd801f038e02bc090810d0e92005a147c28f0763052c144834106860cd41d8897c851f007c0a5826d0d1e1a1c1088699041e12cc2c78423072e2174bbd828f0f521bf48e985290f6e46f22c7c01f0296084410781c72ef512ce087814a84e31a54343800d00361ce40758995140e26747f641ad829608448a88271232901e60cb81ad1e29007e848814b0422083cbbd810f10ba4554888826d0d1e1a1c00a801f0dfa504427485290a2a46948de91b100f2019436b88b326a251749fd90d923a60704a10443f8c7617ec32d84b287a711d494642b3935a25cc53e42038ef628ca0a5c89b04060acc38b8721006e281c4be845507a61f442088417149a28cc21f8a8502962874160865d273510fe39080370e2e15cc4be43d38e2e1c8401b897d0ae612aa159c89b04060f4c159883d006d0ace41587b32c0626b45268a85087e084410782b3056a199454586870d3215a453b878f0ef216bc2c798f11e520e822d7c00d003e0dac1f2815102d6426a21fd603150a20ac4d6897d15161a1c006801f0d32105c51987910ef610fc158856914ee05ac7888151023e423a2b4c75b2d3910fe108820f056e070441343d39136084410783d3006e230c23d8835302e18ac42a978b0eaa048415b43d38406226c2b98a8b08b2052c50e84ab0fa2105c1ee84111466606c52642038406226c241837b07a602640fd84ab15a2052c3e884170c92201c42f83dd11020cdc14443d38e42112c1bd81f3087e052c23f86d50d36269419b83d2887f226c1bd814b0e4215cc0fd844b09062984512843f0f4212ac3e883dd082e16bc9aa8355062622a21bdc1f709061a3c34c882b10c6259c0fd89912a821fec3278569060e209c1f587ab038a5dba101c37b006e19cc40987b308d21c5c101481386f600dc08584688f67580c4be8a852a82204a339c037117511a6237897d08ea0ec60a58a1c86f7226c339872105aa11a434786870422003400f8699106a4a0c22e8491081a4e3c3c882890f56387c74486371cca3a2c1bd83b1145d19ce23787210ce61ecc23a8a1c8ce7226c23786732a8222ee2378473149919ce54284ab2c0619cc3e884710822293244dc89b11761c5c2b9896a9177226c45d809913b922ee44d86d9006d226e45d889b13ea267c0fc896a933f048c461489b9136277423d88350c5607b2461c213041e230c01b46d58d1e084434c821508fe1b524ceca8b0e3229ba4ccc63d0c862afa4caca0701a229ba4c7cf0105c63e4a4c5c08709a23c924c4c3551051249e1ff892687a726f434782110d3208543d483d31219260eb45898192924a14ac842038132080a4bcc3f51101216e24088668667084410789e710b60cca4bbc2292d3d25d6a7280490b7525ce3cf95690bda4a221d5c231075525c615d803f056901de36e807725fd25be022939289b7070c26d41ab89de06aa4b6c007262924f631d877b127a4b724b4c40f0f59259626484cb0a8f151c2a285a10c6525361ca80f4926b)) (q (ReplayFast.packedGroup 6 0x55045a483eb0f42128c3248b750cc6540c296895b12c222144a585772e4e548c3b8957916f5175e2b384b88947176430284a32b7913fe08a8b5703e62baa1d8c47f054203049d9411589721a345c1811507625e0c59c43b189724ae44a48891327255040b78b4908e60ec208acb8309722bac27f8b15022a2ce40a3877b0ab2159c5b6411588f612e422d811489ff1b6425ccb81097213fa283d4d32c290d460a58350897312e45938b8108f219740fa8aeb25822ce42288507162a5f2c5c1827325721dec5a48949129e52ec0c2840f250a222c218969907aa2bfc3cc821907f2566c3fa450788f207d457592c1167227445a482732f962e0a25ccb81097213fe0fd8b5689732e040fa8aeb08f64b0459c969117064ae44a492852a6e2dd2255c1472b990f2e1e584a5827201d40c644a38ef22dea11bc23729a225d217fc6dd0a0e137a0efc1df03f218f425284a32c320bfc255895b2b0e263452d84ad0ce512ae17f81df03ea26fa17fc1df0c7a179417f43338ca600dc3f341df83be0ccc54384ab03e62712255c1df0bae12ac1ee81df06662a1c225846f09fe22a424581f7132612e42568411144e0cec4fb44b983be12e453144ab83be0ccc543844b08de12ac4fb83ff09fe22a424581f706760d044c98a27142612042df8103095a0b240c197a289ff077c1998a8708de4a14ab48ac88957077c25c8a6309fe264c05381df06662a1c0c281d509562b2227fc1df066607dc54344b983be0ccc54384a509461e84ac7895b1106191c55481df06662a1c0fb856b13250ec63d0929c873b117c3fe8f1686670ccc1ce81df15920ec44e282ff0d1e17642f4816f153602a40ea840f0d490e760ef839c8763077c56481df07622aa432385ed05fd0ec60ef8ac9076219242ee894903be12e495c8a448973077ca4a86a48763643c569433383be264c0ef8333073b19245698647321e2aa2199c1df094a128c34d889f110a0ccc420894912c2226447481f1138a2b2423d8ab50daa284c22a80cb03c205041d88495148a5fc453184730f4e61c41aa839d09fe1cec39f88a302de176451382bf03a60cac1ee95768763077c3fe84b907622b4c5318a272572103cbdd8a448dab077c22e94bb0d4b12e4531469b83be175a2eec1df094a128c2ee4699828e0fec955469581465fd404d801e8d0f03040e897170076007a2f0c81712be54da2eec89f0baf198c55a45998cb61fb22c7d59d066e4a822a8c65b0ab91426b8584690943068c0f3446981fe11a224fd60f075a11a607d801e876712040b481e6875b03fcb02439f8f3e0e7a1d4c2430771077e1d981df0752190c23485dd0d320eb2234c661066623a41d981df0ada64e40b783ad073a178452a954113650ea61d483b303be128425186430a120ccc46c8ab10aba156c077873b0e7e288c23c930d2a210ea61d981df0ada1ffc1d481df0c8611a21d4c3a9152d11a62ef82fe87530ea456643b383be0ecc2b684a5094229ac53f85dd093e26bc3309541149e11cc3d38468893f0ecc53f81df0c86052424f856d14d61774252859911be12942518661113d13fe25284a10b1d0e7e1fd87cc83bf0ecc0ef8a790d2a192454683b30ff615ccb4e897f03e226ba0efc69b0f3e1984343856d327205bc347839f0c9223b497588cb12ba175c2ec81df0d1a2a7c4e5855109fe266a2a8d4f52e8e28b20efc6493272127c12581df03b618140df8ac515463ee485385512b89175eb5080ef0cca15b425284a30bae2a7c48b8ab88d371a1c2b38aa48d0f191c34a869b1576192c3328687100219e234dc6950d1e1a660b799388d2b0ecc2b68a6b14fe17a417f468f894a128c33088f9073d0bfe25284a10946198417f46878bb2191cc9c816f075a2aec3438605131a07c44df43ad8cc20eb2343d4f50ce7288c1d88ab085130a24b2287e68c2f229c4a043a98bea0ea22ebc64f0ffe19e21d6c4a509420eb21bac77f06e917463fd890a8b5f038c00f84c30b6d16a600286328b3f137c98a867f000e13221d9c3b30ae607dc2b689850bd226321d9c57303ee0ecc4c643b1894a128c1d8459d8c9e1fec33c458f866643aa27fc49f0942021427f45098cc62ac225cc4a509461984a8b9508896725b426344ab8bb20ece23784a509420eca234d79d2ad10ece3cf95690cc25e721c7c883071d0ec6a9b86632a2d0eb619988e90ba10ea6324849f094a548c3bc935a874b2004c0a439f894a12843cf85d6873b129425087a70bad0e3e4ad956886f705040eb42ff910623a417f43758b3a185c2cf422984521be415e437182d207ba1a8c2c908620d8c17c92bd008a007a1a7c34f243e13bc91d434f89f613d4906434d86ba0e7a199c4a3094a220a17fc79f0b9d0ace1f583ef07ca2efa150c665035a07aa144c5490d7509ce31d95332b0d09c623b96992be2095421e879930520caa126c1852c1e073c07d80ff01c508b639892e484470ce416096b510e222f2110c9350cd10856081832c8427049cc474211855e43ca098c2a10261003600684b8841f00344994003801a000a103c00d0a110276006809c830f00340c3412b801a04aa101c00d0b51037600680dc840300341d641ff801a0ea20ddc00d074906b60068350834700341a74169801a0bfa0b2c00d0499052e006822c82670034111410f801a0882071c00d040d) (q (ReplayFast.packedGroup 6 0xa7c17c49998016089c459496f859211744b7499588f20b2422e84430e9621521a8c36504c20d424c9c25f097926461c682f6931b10f409f817c930b0314afd497f844e5cda4bec2250a624aca3a7c74f0575080e0be820292df4b944b782f892f301c403382ba92db0b2422e956525c925ae164977f016600fcb9b49678d2e5d424a0c63b0c722fda499cef904f63bb235ec2fd0d7a0bda492c6f9308d246e96d9852922f1184b5848fd898a1afc47e490f8cb614b42ae490188725b2a47dced905f5216e164885a91ef01049be48f5acde2ba40a38b3691db105cb5348d98eb63cca465d8ad15c1231e20098a880930bf417d804902f91c1e38388c3818a14e2159c8c70566230a463c2b308020fd45de48c397960fec67d48bd9b0a344c3bc8d0c91770fbc61948b386d21a2c13448a78e16008a2cdc7790b35226e237847532110dc624083708d8f47747b184ef23c90d3e1a786c691331d6417d4881ab0e356a198c417044a026c19848718e5e4af2431c36310cd2176a3693ce906b10e4bb1817c904f1e8448d480f87da422a3f9d6910e5e1ff43f4843905f253bc05c83952fa51eceac387a107ca547a3d7c7a12732561a3b3c7712f191c962fd866a86371cfc18d95368d3709c43fe853287870f0c3ea8133065519ce6008dbd180d14ce13888270c9e045433286730a6655043fd859d0ada5a742b380e9101e0a240fb87ad1aee35bc6c0868f0962402a339c8272ad609c2299c1f703e22f7a252c4a506510ba615f82e8874b4aec2f786c108ca1cb495e8045059219ec24080f510ce5a543b381330a66008a189c86d088e11b416097f930ad0c263998725004509c608a87b310ba0c24189827119520d0c62e841903f219ca138c313061221743d981150d3611e41d2830904e11a6e67b833d0a9a3172339d3791b850c4e438830990ba1ecc08a869b06120c4c339847926f2106420789690f5e047408f86650ace62340748efe8f5f20441a188988ce7576c3394313862607dc64488630f5e35f2347c7a11a750cfe23e95ac86271a3c44043098d361b6441a864906121a6c164885d0f660454aa0861510c634ec6be811d1aee540c4ad88cf1296150c95c870d2dfa343a184c11510ba0cfc34d87b32a82192422c811d03ee334469d84710f420c4c6878461082e0894184929b2a5a5552184c94912a64a1440c87f303c20c240a09704867f226c621833f183d226e1a3833d19a11a6e42e87b3022a209c44d88a30d36329c1a18c5b08f2575c9608db9086234b4331984b2572546c6b148a383f2329c19c8cf49137209c42e87b3022a1a6c44d8cf52b9234b4963845d2976358ca818db89137117419e92c318b522663d08c36843f197410f488198ce0cfc644485d90ba220440087b30496226408a847b3272159cb4e849501d2203c6df8d2f02a24de40de8fb09133217436c8880910b5ce44ae4881849621c608a81f71b11217612582718d36370a125c2710ace09c412588010f66045423d98172d3a1254074880f10ba1e4c819452984865d0a125c11503ee1ecc13885290496218e33284812a8207b40f58d3b020a068c6be950312b6252c94d92b92a461dc46878d810c0a2402125c7b304e214a408a8d77019a191433284812a8207b40f5824b1a7604140d18d7d0f42198c296950312b6252c4418ff323a64a6ca918577008619d433b87710b7236023d7d6ff1aed14a608a81f704e2159c08a87af19a10c4e22995411a760f941aa981312924b7432285671aed09c63d98115104e120c18984790d3636e49608d2d30561dec95c8949129e2544942888b10de540c6b18185081e27441388ca718b6032c1fc852890bf05740e9485d8ef61de4694483d8df21a54b0e4827904e20d60fb8114905722a49428721aa6e36e2189c115104e1a6c67a872108f611643248cf50f661174a5d84912582358c1ee8d2d0f420d5496e83131291209e08a81f91b0d1f9e16487530eb25b7417c867f04791c5e38b87e6902709cc66148118f4231f2407c0cd019632623d9c80f0f663022407c11503ee088a3eac7d5265d2026112927e8fff24943ff41df83be6012403c1df10211ffe0ef88f48fcf077c47d47d183be243a33ec1df0cf91c8e0ef88f68e2f077c40746b783be2022111c7170ace088c3d98bdf0e2e04545f98479074a2fecb7f8ba684471ecc5ef87170ace04545db8bf308f60e945d3822317f50f0623c845d05920f04a3d46b18d62117435b82c9274a003c39182a70dbe5b5c01187d5078519ee240873108c20b24b52867b2da2215407081332e060cba3dbc4612d5e08940b093948f6707c408a47af9aee236c6be478f86aa422a38bc69b0e2d1c8665395611b711c5e08a81f1180d1b5632d8bfa8d4b1e4c8dc469b83f20452347c345160919ce3398c670686307a339c339067a30522eec0ef02de521227fc77b12f112e61ae97808947573c13180752909045627f85dd167212e4251864f022a2d5c3fd8b752a820c1cb4e8b490bb22dec33187a12bd9177627f84b9094655045a487a10f5a1994231864f0b3a1fec2b686050fd605b45b18b7b2c8a54545b644a3970613fc25c86492a822d242518b3925962dd22ebc4810c2a07ac0bf816889472e0c25c84ff2a822d242eb8b6d0946192c5bd952312924a14a818b74894712e427f811516ae) (ReplayFast.packedGroup 6 0x11ec22e849107ba191424189c1021609a41028bfd17722134296866308ea1cfca9b895b12ba257c4a58883112a21dc96e955525361d845e3870d0e261c3c3e8949503fe1b3c3ce8bd3172a0afc12483a90bba0c821a6c2e918162fd45d489f702ca2ea41748c0b17ea0d345dc8c0730561e7cace8949250a1c5c3f8873b09790d360b28bfd17520ba46058bf5069a2f4c49f9502869b52546038bc70ef65e5cacf42e9aff60592159d85510f221fa0ffc22508264a0c01787db31e105967078bf503fe302c3228be105660ba42448485069a2f4c6058be110061e8427f8bb90592120425387450f5a1d0c9018165083913fe226833b13e62e544ad884312966174b9392dd0e1a1dc45e396af2e4a0504a93434d8c8a0d3460343818cbe14b438f434daad2256c4a5985d2e4e4b743868771178e21549528bb906762e54204885885d307fc1748be118161134b9d890d180d0ba60ff8c0b17ea19141598c0717c211bc226890d2ad213fc1ee96f312b62f1c4a5835d2e1a5c9a159cbe103fe302c2268bf50c8a2ea438c82b3090a1f7c4a492852f3d0ace38c8be1089a19141598bb91172195c23787df12922544942886f0fee1cec1cc80d105d10ace38c8be10c8a11343ef89f5129107fe5fa81ff1c1e2f841a6892f0c3e22e45dc865318061fa43b88be1089611943978a0d17a60acc244833b172a283c5e3835502a20e045fe87a5110d283e497861f0e5e2024b928439024607b2159cbd30fd21cbc15987a10f0a474c3d593f30db61d72506c8b9177211fc1d681ed03d603ec0c481ad00a2012417d8231044e2f1c5ca8151067642421a6c34d17720b244f7c75307310d36237834d091227ba505c6632a6e4e5c50249ef8c8e2ff4603982b0a5a54dc3cf838f12ba300c40a8653136e1dc43e696010ae22faa1a6c46f0896191c5fe8c07305614b4486838f07ea300cbb88bc683ff383c5fa8a0b141a0c0c5f081ff17a65bdc2df816f180e60ac38b87ad0f42257490192eb083a56644f741ff97c22ea4224846f02062ff4603982b0a5a55a432380d112b6258c1c78843115e300c0f08141069a122c1a08b9528c2096421982d103fd28365058be117fa198c5068bd32dee1e84ac7895d112a4bac2df816f180e23fc1dc9599178e090460197c30e960852506ca0b17fa198c5fa852d17c211bc5d484490206301cab4864701a2256c4b1838f108622bc60181e102820d342458341172a1d4cafe434d87ba0fd41a68bc694172fd45d48bb917fa2f8419b82c1089254dc4ad8963108621b4457935507ba0fd4b9d8bc708c60d7432380d1140f5d340f04a058f420f9443383552a99209e4af887712ba22544134a03881a4de2500c79f181127fe32585b88ac3158429949fd8de6021c77c46e38dc6137a4fdc0af25ed0e3e2bc838e93f3609445449f795da5bfc5fe49f5a50a27cea9b8bfc93e3236c5fe49ef9216300a433c45127351296252886693db107415e49eb86ba0e8a4f4c4650fde5f0cbe949e787165f4a192c2c904ae0c94c1780508e67119439989768dc7022c3714863859211f443146a9b1f2230435449e597ba05445df46e38dc64fac19642b3856610748cc49e38ef60fe48ca4989819a034456c493d88a6262238bc93d2a121c5c5e9493d980e53d45db4717a9ea2eba26cc7a31279135e26b84d90e2d27863cf89c4939f54240b989ce93bf332ca9b8d74931f263c79849dd859e007a4edc4092ecd0c7e17c831f0fdd27661fd8b2e93af118416489f325452756215837c86db0db4c2b49d392062414942894b2a122c24ace8b4c939f1e9cac649cb8f3e24f21a6c78b0699266e130800e8e8b040cbd285be897b16fc1cc821508660f149c443c1ada204ca134c5bf117218ac0818481302e51ec25e93030782266c03a874504d114e638389cb0a712736028887084b31d1412c49cb85a20caa35ec0fd0202007a12fc00104bd144e28983f727890f0e16493250d7a00041e1431988e2090c18c49b581123c8245bc1f915ad1b060fc8adc855b1ff422f87e90e5e22dc17e82f92fa21b041ca89b5055927260fc8aee8a0f567438c80d10a0d271e32d8536938b19741e387f0938711d4c4e49ab88725a42119c72b04652266113889884b70f541eb843d06c60d9412e825b029626aa11ac05106120bf417d82cd02fa08d401145fd8bfa17ec2f88be69333001c4cc449388ea124a3d7c4730f5d1ac63aa86b084430704110469988a21a624dfc4612b110a8623f82a08a2311cc288487188ca21c2125c7d9049508462938210937b0b24a3049bb88261e4a4c8d47b059211e422e89908693176c1a446cf90aa5af2288c1730d9d123e1f7848e865f12041974035806a14424dcc0ef07a526de232872f0fdd26d69f88794936707d45eb49b18616458a4d7c1491a1900f601e81288b2711242c9458f889a163a4d6c051256526ae02882fc8a6f11d439f83c70fed0b4e29b82d2845f08bc3628041056d0ad615a82bb007e02c212fc2c904bd26a6c4597a2934311cc4d049a7a3d2492a4d2d1bd22fa09bc89a49a3851a44424d0c4751639267e1498279230121ee14982852275005e43d8016855b11743979773055a0be22afc65b0abd26760be82f6932b1be4011435188ee1f5212fc25f06a2110a1dfd3a5097a0efc4ca499b859211749d284bd0e96)))) (q (q (ReplayFast.packedGroup 6 0x226421e843905961422189c1ff002a0c4c41c892e862700540ff831307ea20aa1c2c1510efe53e4a94838490570dac232872f075a4a5c0c2960f08fe189c30f80fb136e1dc4be9843d07725844071820f2e16142417d9329013e16dc2ec86070eb64c54236c46f08da33d43cf951f2ad111b61ed8c5b1b3e0cec14843db8f3e547cba343b9a80a099c1ed4313802a0dac12dc465252e096c30f89b684b711fc0c284111312096cb08940484ff53ec0a897dc83ff0c4c13f801508da0ee463f8c7508d622e46538657194214b40ff8ca51037242c350c7592f850ee600a827f062611b419986a12dea22e408187ad2ed6187c12c84890772474a350c0150d421ede231810b002a1eb4bb585bf0902040c3a2817f030610f4167815b003e009404f857102521b8cbe68047008a07141d1871b0f121e141a081331eaa41248d791a32376472c27c883a8e37316c62a868518991a8620b87ad2ed6480c45c81030c3e09641dcc7590ea608041688398866711bc2248d052ffa1e842df81031a5a60ac0b78d252a122434296895d068207fc44a8c2f1a560ee412c8241042a1c6c3a18753066511b61b597fd08da31fc1aa85bf0fae329a236c36b2ffa11b420d88b909021d143d6976b0cae0afc8cb834110ce30e2236c46f088e11b445c85bf02061eb4bb5865702de060c0e2825925fe15c42c5835511fe18fe44988951052257415f87f90e760e622c5cd591a921a146b1446d814e16fc24081030f5a5daca6b92030eb61d4c15e9617008a068a189c015095a09fe00a831318d209fc236454398d211b6662864701a211b465b8cc507d61e842248cf50f5a198448695090682256c4ae8c21108622549758815014e105c0f08f61028233b40e781d702de17641dc85d50f9a1f3c02b84d10d42162a236ccf501a2191c22486610b6654249cd895b05b6233c2a18cec84ff00541ab8cb704fe33c431f846f252e195c67a881b19d90d5e63480d119ea16cc3dc834119e226246104313802a0c4c1ab882b18ea31fc225864708da0fac3db833b182e105c650852d0cc61cfc63f87a1194e1eb41c7920323f632943a597c290570c4c1ab891507d60cdc225890d1056164a48acd0508c6034416083370896191c236899b07ba3564a9b895b108621b448a88289337164c45492852a6e356248ac353140d0d5e189835718fe0f7c1aa844708da604c4549355141632821abc31306ad228639f891490f3086461c4357888e0fd42c988a9250a54dcc13431388da0054323831306ae31d413f8ca5252e195c6538ca1103714b41c7435781a20b0419b844b0c8e11b41ab846306ba102c40d88790e2622ac421886d140d206e1ae80a70882102c40d435786ae1cfc692442d81f6029c0ad81ce8627112c18992972c1e195c65380ef19421cfc2168ca513120eec60b442d8a5a191c2bc88a08627191c23683370582034421683131156164a4c8c47f2f010c4e19b844b10860c4c0f04989814e104412647b7a6aa22a4942978486af4a5cb0786571371077e403867d03be0d5c1bf433185921eda0aac417066205544df49318af2545cc38487990f230ba474c46f2a3921e623f84b89037061424f8155039d1fde0288128846b1044232822506ba53fc1cd878502aa08d23f8c45130051f6e22894f90efe5f5a3e8cd870f7353e4ab6892a8f6f16fc2568481020605fc0c1874500a2535a3d2c97904051e761a892e329f10c7e232831e8ec31e8caae881b06a10cc616483308bbb0d4cb71435182a20d420adc15502b6007a1a8c77f0f710cc619889ac85130344645416587fe30ba00ac16505121c5c00a432187ca559a00ac801002a2b945f98bef32721b642b68f3901d22e845f280cb0641005640085dd0c96120c00a822308f61994b5099390db215b479c80e9131215043b083512a2204149bc8433086a0cac99c83c50eba57ec48e435186a2236cb7f8b9686a32ed41a88ba28ec32b9c1908ae2802b20042ee864b0cca5a84c9c868d0ada19e4077816f04e22ffc5f685d9002917762ee8bf317e264e436c868d02de2e845fb84570ec1177624185dd04461b643ce8ae917f25bfc5d2479d88b264e40b787618cc21e7cacc92ed2a4917763468271180a64e40b7863f0af21984500959911d2220c2968bfe8b3714b439f863f0f3e54621dfc79f0bb90d4623a82e8869b15e42cd428982ca0a2438b866517b214cc5708bdb11b62ec4240861503d603bc0b7856d17ae17a400ac4d1002a582c498432189a24062174c93f2ad10a260b2871706420ba4144853308de1914226956912b6252cace92dd2e4e61743b8870d069a0d4430a82c92dfa0efa1a8c1f715b62b741dd87b715ad0d360fb8ad885d30d343fd956b0ada03a44c482e9006214cc268879f203254f481a428985120d444c1853285130d34332864f0ff655ac2ce856d05120d440748989006212c4806471f85820cdcb0347178ae6059202ec05d2b391c4e1a083ff091517763d08bd08a9f5d7cace44ff8e32567406895f312a10efe0fb8adc87532384495435183ee2ba21a6c1f715dd0c860fb8ae485d307dc57341ff8c7e0e3a0b2cbf502ca11ec1748c0b0c8a0d3422e9817092207fc57689f117720b245fe852d04922f4ca81895b119e252c96e8bc71322153c3674249859211741df835112de1d2c4cd814a83ff) (q (ReplayFast.packedGroup 6 0x53c0dd820508360fc43978465041e03241568cb71a0a30bc692833b0e7e209ca9b420f85f60bf4a7482bf0f5a5dac02d91db1ffe465c29e84871a420f8c672420583761c5c0a7872f040a194c100892f136e10f421c82cb0ee206141d697810a12083c07183dd013e0bec0e894e90bb2181c3ad931508da334c1ed8d86840b06ec0a787170e5e11940c29297075a187c4db96112fa610f421c83b88377053c397820511365ff40dd865304b635fc6698d111a7a54dc135c45106aa09aa12dc14f0376194c4db892f040a5ff438b872f08ca096c6908647089620aa12dc14f0ca626dc3b8892f0e2e1cbc23284470626354c672982510560d5444381db30c906ee12d80c9040a5ff40dd82ad1a4232dc6828d251a56191c22595370cc614b44ad895d1086220c40a81e10b121634ac242ad8626354c3ce8dae84d70c7c4ad425b840a5ff444d8717014e053c397846505f60bf410b8227087a10e41658571025214240d180ff03d61eb4c1593150c165dac30f81d10b1626dc0a087710fea256c44483831371081638b825b029d03de01180f7312d080632989e883ff1ff405c89ab055906ee69e8d832ffa1cdc68841778346188430f81eb03d210dc07f8469037604fa0a7c56b2ff6053c64581f3029e326c199871702a607fc64541538ffa56820a7d7fb040235e40a781530666242c6c18455029227cc425861d1b0d054e1008333029e35e40a98d3d08e61e8422a817713e605242a1417790824a14bba87f4815f34f43d08473031e5cec3d68d870cc217b4c0c81732a1225cc135835312ba1bbc3c597c30ede2254975874b015e5ca42ea8241099e1bb20a9c2011af2053c0c78d870bda0eb46bf815319a627d462285710eb635c498a861309a21bcc91541538cc20ccc23a859b0a85053e1008333029e242c6c1833308c61c5c2888d3d0f425dd46bc86471b0e15e40a98cd30b7e35fc0b7852d11f256620a9cd8706661c5c23185111a7a11ccbba8d790b3635fa0a7c2010666118c38b85111a7a1e8423997751af2191c22a828902161fd44ad884303c2081442681531052053c6c34153857e0b044f78cd2829f20dc0a08a8308c60dac1a98359029e360c0a9878b2f865a6c01283a3082e572a0a7c7a108e61fd44ae92eb0c8e57ac1c7814f02ee14bc35b420183e6080419984630e2e07fc2888d5307d61e841d78ce50f6e1eb412cc417240508060f9833308c61c5c0ff85110f060fac1d78ce51172040c24087b70c3e535c12c87590ea657a41688200875f11bc22482c1066e164c45483af1b5114461ae960f030a0eb420580fb02b614422a1c6a11b0514460e780a72f810f8e6d88d53114236a21abc44f05822282199d7fb06660f8c0c7856b191607fc64d4333aff60ccc2b58d1107c6063c0ff8d2086675fec19997fd0a2234f41aa844f08e65dd43d0835719a616fc0b7863f076d0d5e3d0977508e60d5a288c3e306665ff42b5818f0f0607fc1aa89ad0a8616fc3eb8db086af270c4ad973e86670ccc1f1818f095a583c4c480ef0ad6144441d8357066a35fc6c382c10f3e218241dc1ff10763392491cf5901d6038cb8c47d186c6055cab94333aff60cca3b0c8291126203a39bc3550fb50cce39b87611a221f4465b83330ad634823e8cd111a0a11ac22497fd05820cdc2c988a9075e34923b0c7372ffa1d846c18d3d06aa20e46c3476187c61cdc3e8856b031e07fc6d787611b611f460c7856b0f051cde1f187371a2212b4b078cb71a4a60ac077871e8e6f0f8c3e884ad19a633c467a846f0e6d1f461f1818f0ad620ec6c187d11af120ee0ff83370b6636c23e8c2890fa1150e669854319c91e0e69e81ff1aa5144662281ff18a50d5e669835719c90f8ebfd83e31076322a1f1c3e3141a34421f1c99b17c2051c3c1841d1a7a1e84239835507c61eb46c391970a22248c449499b8f0607cc4cd49ad889e27e42c9499bae76266c2df816f1359248e22788892b8620a23c1c78313ee273c4918c8b1a222f8462283f70432051c08185bf0ad627046bc8289084641dcbfb8fc4924720ec4e789f72de6108c08189c11416248c506c1f3178d282e0f98b94940f0d0419b8c2093ef273c4fac255020608541d685bf28c20624167801f014204a40229626939f6034c1589cf191634445f08cd31afe361c2278475028e1cfc3cf87f912b6210c4f9856b1af127ce14489f18c8e07824e7c44b03e62ea45dc8c07066e24324e0d3c729c204a21bdc37b03c126e66928d2d0d0a34624d6d80917a5266e5dc8bd317fa239616088e4922b270c4ad48ff8bd25432135cd8317c2361c1358579139d2396331886691b317b41ed481d884a207244cc5ed0ce50ebe331873f250a21cc1d7889c907707cc5d44553a77a56d42a94839925623943f8416587ea05921c2d683059a1e1407b4235875a0d74205847f097208d412e968e862707fc3978313107224bc329838490730c4c00a81ff0e5e20e41c2431f91120c7c41448398ca626dc1b597fd0c8e111c232872f1056106c4f482bf087a10e416585093056001c04f939b04c6236461c482b8ee2029c41580c901b603540d1976b3056563c4ad895d1086205441c438586d65ff4b6984472ed660acac7895b12ba258c4218889112a22bc1c2848b1abe2814678483983c21f340a09844863f0afc18f482b85fa) (ReplayFast.packedGroup 6 0x40c49a83012d8e116c9c480eb0ae219a23dbc8852a11035e4818905250a252ca8480d68f2f087c56f47838eda52540fa878303f2526a3c1c21f03f22b7a3b6c45b06d610543b6476f83f22c4a3b6d389075d1d2e3d083488e8707e43cf821f06922d1239bc93f2a011cce0fc8afc8e4b16fc0c1817f095a040c240809f014e1b9231fc46301fa15c43c5860a872b0e544ba4535820a041c31f40fd8fd61d643f740d7979e2e6cace8bd4818f0b3c07e853501ae031a354d8f90d52230449488be8e471204bd281e68e371c6c43d976c8e3747144d18f568e2f5da44cf987323890f0624082c92d4a11841e084a68dcb2774bd14253a7aa094a36ac4c30b791b060fa8bf28d5f0f740e7412f8e4604bc406431785820cd418b46a1813e007a347c1f517bd196e05395808c7f056c0eb448788c605b21d7c1fb075e18fc243865b195e32d42f297fb197218ec347845d2976087c656468f875e07ec31f84870cb632bcbfd8cb9196a17946598c610b3215ac658406d881e0614a5d97ef131210c403643c7878e542232dd783071e32ec31e83a319a1121e1d781fb0c7e121c0fc8b1a890f5e0c243463f875e18fc32d81f51759196ebfd94950cb607d44a08bb707462eba32dd7fb292a07d45da8bbb175e18ecac3896111a611b42b28bb28c7f0ebc0fd81f51761121e0fc8b1e87a31a2cbef43af8cb61a3c1e881fb075e15ac243847b302e11742a6863d2976124425187ad0cba11d431f879f0fea257440a86a107ba30a468085e50f9e090c8a9917b039a4d9a31fcd23185a340c39f87a104861d4c8c244879a12197468586390a5a54dc39f84871a1d0ebe1e8863f0d5e5fec3608c710e7e0eba360c63d08ea197436086a11a3a0ba469346c19a4634bc02e8d1e8d5f15ac32d40ff8022001c04b80ff01d518fe1e881fb0cba18f431f8d0e890f256c4af96190a6e205c243468f87a21a3c32c863d03ea2f0c350c5e50a6d1a3e0fa8bc48cb707e408a86590c7a18fe2f283c72e8d18763b683688bab03340658c6e8b5f0aec4b888048b375e84c92458dae925212297c1f50d811446038960487a307ec1e885112f0614ba2c4c5e5292d14be2c4863d071e14bc2f2953712c2234c23685711add162e3cf868e8b130e3c69b8d7d0a8718f41d1452f8cba14dc10f8d368a230f44bc1863d0a665d1c4b088d30bca197433544b58c3662aa216c3ef2b090f8e29684b487a30f8c21683d0896b5864243c5c10ab511b632d8724885b54dc4b088d30c7a10b4234c65b0cd510b62b893d6881354245e543e388ea19740fa863d17f652dc1e3956887a30f4432d863d03f254dc4b088d3293619aa1e8c1f903ea2b9a1c1c3eb07050ee62f289e0875f31cc63785e50f3e18e44e243a38bca087a1c7c47f06ba583c20581852f020eb421643858cb21b521c1c7a30d5d0dc62f2853286b300ec9dd433388c61e2cbc6432590065f1a189c7a72a1223bc9534309aa122d1a01ec797008600f2175cbd30f4e301a075c1290ad603aa168c649089e034412d959d1292254c44e88192b650ab63bd87cd127224ec473894b2f6d0a3e32885ae830f061c3e880dc84f324cc13c82931fb9096e38c80d105d6567212bc28f210d08d6ada90d10eb9083e9e3855283df52ac0e841a1809613220c9cf7d248e0a048ba414f8cfe137a080d837240102662b5814f08ca1f4c080809905920e64081848110b65b4425a83292e06036c02886e504ae01d4184837113ce187cc794099aff6026203cc19300f241c40d08f0682ef5ed46b840af81b65afa04cc0af02ee063cb79814f02025dc404c8421046a063c3d687a10c1e05d48f54099820205dc0c7814f08ca1f4c1ae847f2d665c4416581ef0132083c118894d035a51fc37483d0841f040423f814f08ca1f4cb5982cb0e5e0bec06d81ad0246079a0f7c7d308ca5acc165847f06ba5dc439789b70c42187c1078231035a07bc07f898d072601b41e8420f85f654bc06d825a815f053c0808a0f029e04040bb818f041e07cc057425ba68607aa11ac1f31a79083e3978809059a10e4bb8872f2e4a089420480db122e5bbc9a1809904ba276a080d7fb020105d60c788988203083c0a788710bde011408082c908ca0e64081848110b61d0c19489a9064a1ccc0ba420f829e1cbc0bb818f301a083c6698d111af235fc22881470c8e11d4331873f046a078406482fb1b0e085c3cf859b0ff2360c4ad86531112601c4db42358e7e198c23a8841250a1fe43cf8d86841f07cc0bbc56b02ed06ee21c843d08220f420bbc14f08ca1c5c3f9814f0e2e0cc40a781bb2ee205dc6698d791b0611d46bf86630b36361a0bbc14f0e2e06ec11a97710e5e119410796f504b6035406d8177034626dc3d6976b3056563c4ae88150ee21f2c3e685d9055a07541cb81d0855b176405493fd0e361bcc254425b85f60bf411884390596068c0f581e70c4e03fc0ad898c846b1cbc40480a7082e0e1442c420f829e06ec11a87168377053c38b83310375081622387a130624b64ac74101801a040443189cc8377053c39781bb040a226c12d8201057e083c6698d111a7a311422887a106aa1d82107c14f0e5e06ec12d8201059610e421e820508360fc438b84652e161424107800700a1096e0dd820507e2096c6698d111a7a31146c187a106aa422caf187f084b7))) (q (ReplayFast.packedGroup 6 0x15ec26b419f83f62d420abc1f903f62cba010c1f9004103ee0fd8b0a80430ae40cf801d0c7a0084c87865901f61a4cc87847b0ca219642f2821f0cd62d344818185252e4a143e886272e8e2cac1d981d72fde057426186e9280a16f207dc6510cb20ebc1d18b3d0bca2cb49778185252e1dc43e883b30c4e057436a4021803a18f432c80210bca1e7c33587cb1206583c46b88e701de15945a998cd09a212d42a840218c7a196423780212ad100e61d9815703a500760cf82b90ad600e400e824d03f60b0c1d7820b1aa231f4409847501f50b0e2568d511a0631f4a1d8d56849b00e431d8659049a1a4c1d7424d8cb2007401c863b0ad60ae4256824d05861a4c63542c38cb218ecace871901a2254446896150d263402126c6590c761a4c67f401d8072007413983ae803b007401c856b057222e42df865702de09341ab8c72849b0d5c39b8d1e81f70b04168401d807254244b088d30cb218ec00e40398ad6067c01c80fb03f60b0c126820b841618fa161c4ad049b3594bfd8d3a81f700e42b5819f0cb207ec31e82c306de583c1d681851312082c07d87d101c6007c04f824d03a20f742ec86070cd6240c4839285102a1e7cab487cf25be1bcc8db436f875e18f432c83890bca0dbc1b985372ff6356a1b9d7fb198d0dbe228889b18ee32ecab480d10582256c414884303c20dcc1b783da8713176c69a42c38cb216fc256816f0f3e179416197fb1ab619ac481857111ce23fc6a542c38bca1e7c32c8d370cd6240c47388ff0ae21fca105d60f075a061420780fb0fa21a8412640398ad60ae42a1863d0cba11cc0fd8389075e0d541d4803907ca1e84ac3886706ae256c4ae895f12c205bc4218895102e234ca4283b501de01841058c670926327a105c20b08a2034416182c103c2201c67588c908da4dfc4874039993200e467143a9991200e466843898b7e05bc1ab8d2f2ff6343a1abc3e506aa1eba186c65907c5083e1869746837f18ec34941878bc6271a063c651252e583c1d68185131218a407d81870fa2083c00f80e3013e60fa027c651117216fc0818725018e0d5c314818302fe068c0df80dd0986013ca6b855286f7111c1d44357917216fc0638627030605fc147430d861a256a1a4c3492a86252494295092e8e32fa1a4cce707123552184c2b9160e2cd459985991679075e2078a20833f12640eb82b9033e1dbc0fc8b6b166e04541a48b250612583c077849316e50d260eb819f0ede12640fc8b6b01a218f45b9852d069253245bf4349833e075c0fc81fb2f962d520cfc1d703f2126431e819f09b20ae41ab839d06910d5e31e81d709b213020cfc4d903f607e415c8b0b165e2d4432e819f29f50c4e2f2840883af126415c831303f60d5c6c08dad1a52328c1e385d903ae33bc23a82c105a20dea0ebcd290e4a16fc08184ad02de05fc6ae812906aa47dc0eb83dd0f5d0f1e6da859906f75fec6df435783f60c4c24c863d078e0d5c2f2837b075e1b7c64e8ce908ea0b0416897fb1b6d1b7e32c853718ca1fb4bfd8cf286f71964256866b12064a14a848c7b0fda5fec6b043578572343464380d11af617c42ec85e31ada02a41bd8ccf09260d5c077960f1a710dee22885bf095a05bc69c83552a125fb44ad83dd10860dea2f8c6590a6e19ac6678903095a4a14c6e43c78bca369432c83c70a6e33821e3c659095a0f1c6a743a987be23a2189c4990c7a197418983a90be21b7c3a1866b120a210ca7d8c9f0a6e319a3a1cce30a6e369a1d4c2b9075e12b468185f1043d0c4e32e83a906251ccebfd8ce68bb75fec6aa43a98bb60ea236fc725020604a4064866b25e253e2189c5790bb6197415c83af0b7e12b40b7866b120a0c4cb0c8d010a5a33fa31fd60f01de35dc66884931af9126631e81f90ad612642f2811489b307e42ed8114893307ec0fc856b09322d5432e990f16fe1364592853716e50c265a389150611136608a82b9166e09cc3bd95bf168e0f741fc8185284a0954399449983f215ac15c849909b20d2608a857908f618fc2078185297610c41ea87990dbe054408d834916f11b7e1a48b348c7f15e431f815102362de43a58b4c8c7f2cb43a58b3489b307ec0fc82b9165e2d6c0a8811b0af214ca24cc1fb03f2643c24c8114898307e43a18114893312645a9440987ca13621d4c66b075224121c8d87b12910e263bf83e507b50c061aa83e510710ae631e830107120ae4c5d43898ad60ae40fa8385060207ec3478bd917b62e742f280d10a5a1e7c3358599069224145f18bdd119e54e4be1437183ea15c49eb866b12064a140fd84090d1d0ae61b8856b06e20c0415c81fb0bb20dac1d788b90c56187c3138725090262d42c4815f253216dc2dc838909820e4422182cf0a110ae61b583af06e2197425683010fe20dac1d783710e4a040c2df85711e7204a445c861f095a0c0433384630c7e03f43c587850f1242f40998399042a0ae436f86a903f61fce10f8d328fe31fcc40687ed03f61fc2406c1fb043e31da3f9c1fb043e34fa3f8c21f1a691fbe0ec902a8faf0ae4385437186d60ebc1b8876da52e0d74b0781b708165df40c28627020a5a3c0ad826106460c9c3b6437186020dc429983010f9719641e387828e271124389478383f62cfa3b6c13f0cd3073ca02832f007e0e82180c76d06d60ebc3c194950b7e) (q (ReplayFast.packedGroup 6 0x766bf800d83f6003400e832f044600740fa81f90c7a17943cb80d5003a62ec0fc81f508f60cbca4a852f25720ef44a483dd07f24a149c488b706ae242206ac01d03ea07e456d83af065e083c111401d803a061c0ab845d05162744ae4955f08f2035411680e10fcd035600e81870592055c14589d10e4607e406a8115065e116431e896f0e1a1f7c4a48953250a234ca848b43168a17942344157830e0354240801d059207e408a863d0bca06fc0ab8391043e1e0a0dfc0d503f2045432c81bf065d061e0fc80d5003a0454197818708ba52ec1d789a12fc5061e0fc80d5022a18f458f8b5303fe15940c398cc83ff03540fc8b53022a196431e81ff16a10cbe197800d03ea2724bfd98ba865f07e406a83a3075e0cbcae497cb16790e8e0fc80d5003a045431e83db065e557c4e887fd07462d32197c01d059207e406a81150c7a2d6c43883a50bde60b402283b90e760cba1edc1f901aa007408a865907b611742a698170ffa52ec5958b032ab22d321edc1f901aa2d6c00e80d503f22c7c3978465022a5d1c3cf85e512b62574470881512562d5432989b70ee20f6c3d987c907ba0fe459f86ef3196583c07d97a10f490ef63ec82712936272a1d5c7fd06eb054c1ba43a9859211844eb83ab05ed0e4623096b3030a102c0db84052ecd0e1642a80d88073217c01c40d988fa0b2422e92e50886038406c836302d2264c00f425f859211f43ea8133059211f43ea92d704c2097c0a582f886eb6054a77843907510ad6bed897905690dc616094fc86df0be417d86c50596011c2a580e486270f843c7427f889e086413f430d8862641a168d00f03b242a213fc35507c209fa15cc335048643ba139c9e5028e26ba039d3151e7201cc0f3419fa7fa4c54039812881af186c2ad407588ea5f8a006c56b04e60034be580d503ea09a415c807517922f045e18507173101d606a97cb04d2067c0fa838507c601d42b893d701ae19aa03ac0d52f9609a40cf84bd13ea1cec03a419f83ea2e9c5fd8c090a0e1b0203ac1f501aa01d40cf8b910bca0fe4189419f81aa067c1c8959c833f07d41f18a010bca271203ac1f5070a0f8c3498baa801b09cc06a800d00ea15c40fa81fb17b21a3c5f18b9d033e26ca03ac5bf02de22e432b8103090207d406a82c90782129c194873b048201d41688189061a07d40fd868f17961e9c1aa83bc85a3014409485710e9a04c609882fa801b16fc081848101aa07d400682d105720c360fd8bbe85a3035431e88b90cae0dc41b580d50902040c2df800d03ea199c4fa8423138207ec3478b9d171a179416885710c250036164800d094909ce13997fb06190c4eae08bf6861b03541d7863d03ea0e14186831317f6231460443138bca11d40fa83850cd6240c9428537295e1fd2186c1f517761a4c5db427381aa18f40fa81fb17b21a3c32e8bb117b607fe39f85372a6e256c4af88170619006600c855281ab15c400e8331003a0dd40ff991101aa0dbc2af856b01de0c4c21f82731a82124c6a1443f9b22124c6cb431399b6337c1898cbc86eb03540fd863d0cba33246b585890a6d035600e8331003a0dbc2b580d503f618f41ba99110abe03bc236843f1b5609cc6a6443f8bf610fc4e3873288db197431e846d0c7a17ec3358903120a4a144a592b91101157e22e847b092252140c1817f03821fda236c43f08da240c46b890f09a2124c67b43758cba18f42c4866b12062414942894b257215ec29b8cd481ab00742b58331003a0dbc0fd863d2ff6197406a90d30cd6240c482928511c2277c1ba8d7b0be236021bac15106e903560fd97fb0cba11441b5801d0e5e18f43298589136e19ac3b8878712062414483928511ae210c40a89df0af6157c077960f0b32032406d80d503c2068c0a081e7086e5c2c02885db012e1aba2edc58b0f99166609482fb014e027c11e457b999a5d1c6be455f921e23ac2af437589620dd22a9c41702b626fa2a8c4d309120a420cfc659033d150e3d387b6811b177c046439584620e5212dc45704b5136632f88fe89af0fd44d644c3887a279a1a6c64106990e2623f838888d318e42344471882e196a18bc471062d130632195f889731984af544b58462266224cc7490d6110262fe97be871f12b41c743e3928200521e3c3af196d04f609e861c87531194c194389881612e21b9c51712c90dbe19883ae86af1cec21995ac86131bcc1fc94ce85cb4ef4b0f95b5278e61b2168c21907f2444a161c2c32df20b847e542c3a25e251c8da424d87f208641a195ae84171ae43c8419f8bc61fb20a6c44f043205320c0c9d505c905361f09830828707540e7860702d503ee0c087d081db03445844021820a027200ec0ed003a11ec010869b25f609c2076c01d004214ca05fc35507be5fb2010c01d0572008431e80ed017e07e432c801d0bca1a4c10f8b19073a2c22076c021003a07e407d40bf83f22c1a010c01d0042196431e845503f203b423d81432d22053406885e50f3e1a4c33589c5132e240c48289d3250a235c42188cf2c1e55a40f08b7901de02fa0a6c6590d262dc20a1c3af2f96179418440ed83f21154010801d0572055c0cf80d10c7a196400e81fb12f617943cf866b138a1f2c48189052c1e4a1446b8843119e03bcab481e116a602fe214814d028614b439e890f01da5854b0c80bf0d4e) (ReplayFast.packedGroup 6 0x346e146d1801a2f82362c00d1b151b060068d788d7b00346b846b9801a2902359c00d18e91ac60068d208d5f003459d46a7801a2f1a350c00d1a551a4e0068d2c8d1f0034688466b801a34c2333c00d180d19760068bd28cb700346054659801a2faa31fc00d162d18f60068c7e8c7700346554639801a328230ec00d1935186e0068c8a8bfb00345ca45fb801a316a2f8c00d185d17960068c208bc7003460b45db801a30e22ebc00d1889172e0068c5e8b93003462945c1801a2c022ccc00d189916260068dba8af700346ac455f801a31522aac00d16ed154e0068aec899b00345c244a1801a3392224c00d19e911060068cec87eb00346694381801a2ff21b3c00d1a490bc60068da2859b00346ca42a1801a363a14fc00d16c90a160068d1884d7003466e425f801a3252113c227050e0a346e842279bb60a1474142238bda48d209fd5b90e9a26f4082813e835b180c266413f827e0bec11395b903f604cc1b28255044606b48134223827e0bec113847d059256e40fd81330faa11744de841102060a8470741fb8e56612209fd5b9027e0bc44de80c104aa07ecc0e9626840b00340f9801483f7048c4de413f937a0304adc82c908fa04fc17c8977008a04cc072982f0d7904fe395825e81ef1a5cb2d40d78cbe1fe44ae895f25d6205c06b85ce813700342b98d8a80e310bca754037801a07dc669401f801a15340de852f01ee14dc09f801f0e1a1cbc0fa84510c921dec3f08949250a540c0fd8cec803f00342a681bd0882112409f829f01ee14dcbfe87a1003e0044060820305f6119440183670f5a0aac901401f801a15342248441037a04fc14f80f70a6e5ff4297810b003e026c038836708ca0e049c992bb0caa1dc401b82f9042e14ccc15820504d500de06481bd0a9a042c17682cd056e14cc37b803704450e06006836708ca5ff408582fd106a187c1c0853286cf14dc3d0852f100607d4145877b2d9e4ee425091d0853f042cc20413f81ee1124220854d0592120408281692d2a1eb40df81a303d6189c1b3813f305e052c14f413f8862119409f81c705150a7e164982f2d3e25dc099829f06550d9e00684810892110408281a303d618a42a680f7037e1eb408585332d2a05a416481bd2ffa465c08e82231ffe5c2c9c9843106ce1cc439a8133114d03de224844101ee5fd40b440f7830a10442248441021661041fa968f124a0f5c21883650f521a2437b80f712f202b4b83820287eb0034085844130821534299847f030a104422481bd0a5e0904288975d0aaa154c1fa8cd308ea031c397846504051556006879f0b665d1466945538216047408f8ef1015a64fcb91857488931104085844908221acc12a97a08a6f00340fb8d3c8a5f0034c444449814611042a684488943047c7cc4449801a089c085976b0f5a0a2c2f797a0888306f42a6810b2c1e14cc22482270f5a06fc220836108721cbc0f6981f05f6189c30f85750192010c023962f044511261a6854d2c1e06f4220c00d021614ccbfe87ad037e0d84397846505fa03241118653070307dc135c00d1a7a3444239826b2a11088e00681f71b061ee468841bd801a15340858223037a583c3d6976b069a202439783619006474c08b906e869b10e416584a0837b088c0de82c905966104b24801e8447118420b98231222110437b8361029507d6006987683b700340fa8cc4837b2024b8992b283071b4416f82e11f890406006804f1b0e00340808d3d0132344423980c68203003404c8d11095a334c23a80c7801a5f8c6c540bb868223a2027c00d0702013c2b980991a5a370c1fa92b91292255444888af0b2633d425685bf1ac606fcc31404f801a15cc04c838108920b540858803009e0fd40638303095a16fc08188b90e4a06fc3d6817f030641bc09486270c3e3e6c8e9920301ba014c1a081c5037a497486385e90bbe00a4047881f106203cc05d81db124660dc11181ff1abd031e00683f5013214bc0638101069a1044503452f801a5b4c0df87ad23a60cdcbf18cf8818f00344c48a070b65013e006809905aa34c4237956913060ba44b18d2b1a4222bc063804f2ffa164c1e3452993024ae2223c5cb0b92170415643818a0e15cc1c0800d088e370c65392b912924a14198872119e9111e006844708de19842d99569011a257444a97e31b8232ac1988cf90776281462f89891acd0e06006846f1a5a31d4ab4895f102e0cc42b583c71a4a348439f83810ae23462283c00d0ae6026225ec4a7134e47a48f787bf24c9129e3b8891323d249343e291f0894b003464597b31b15124e2a590bc88db0034b6f4101801a1e4c0804469801a322cc408d1087b70f6c21fc00d2db51016006986087c7003464597b116b1059600681651a220fe462243db801a2d6458b833716510ef60068b3b07ea2d621dcc00d30f90ebe0068cf91b765c6cba143a3801a5b146698d3d1afe14a4622436da372047c7bf43579ad6332446d8d68869b0034c4d432f8f5a0a2e4018f9b023e474a116c6650bad088e00681bf1b82359c2ef86612a89087e22986450e325e24215891a841f177c9ac834c83ff5d7c3ee41fb87ca60920fac00d03e907e608f8f9683eb356446d8d52812313a40484157801a055a0dfc00d2ed5061e2aa85ce823715e42ef811a82af21e463f40e190da0db206ac2c110c1))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab4453842b0902219c29987ad121a02fc16b82d902de451481a96d903cd04360868771013209d632181798f6605e408a410d813218fc3d9844b01c21f7c235810d01d223bc3ce86af04ea17041a086ad0856212213ac09901c2105c80041b9837209d404c818f1c1d10ae3318554884b236c00e428188da0f8a13dc0cd11de187213ac1b9031e21e20dcc4d90ffa1e1436981b9111e19aa0dcc78508e61e842c486630fea257444a883f12b621b41f7847b2506172c36a81730bda5ca4c0c89730fee10ac212827b04ea0a041e081b92bca18ea369c18f1162133226cc4d90da51c5631d80c9019a0bf43f987b68da71e140c7892d0cd611ec4589817099a18eca538589017210cc47287cb0b7e040c3698745126a5b1c15280ea89b3117ca5342e78906013a10dc45704361c541734447887a5ea2147c255081a11f405c958b086623ca08dc68f0dbe046c3d9801d0d8214b432f86c50c92120407092b9094a252416488d7113e111c2ad928f0ab9046e08d86c50f66136432486df0d1e114c070877b051e07fc3c3428f8dbe2414b0780fb0c4e0414083828f0bb256fa08dc6df0d1e1b1408d87488e4f1e1c39386de920b4a5c24d4903874e1e9c21fc01d07ea0e8c078801f0c3610fc06a48118f3e204247fd311262506560b3819529e523ee341995087a30f44a0248f98d66567435843098ef60c243ee48f38ea60caa1b1c183020652141b183c5086608543a9951086c711f40819485078a1b4a11bc36300a1060e0c1938908660e620c1c753017106060c197ac819f14bc0fb853b05aa042c07488f3019e175c23483e30c8e06040a8874911f208dca7090d10c0e27f435e48f98216033c16a846907c614ec0748fc28303113c0c081e091e7042c07048ef819603443d248eb85aa032cb2548e783e62c7a470c1f316a9234e807922d0a7a4812464c0d11625230637b8994917f1e4c0b388f526ea426a45dc46f08ea0fd245bc087116d22e6142877b05e122de04285fc8d43052435048b183e2196a2c8c1f10cb90bae2c882ea914f1ecc3ea87df0c7e135c35748a190261ecc3ea833b0b81226e36084a12de21e3a44cc4510582032c44e884129f122467f381d92111223e39386d4910b100445d485d88c227aa289c513213e06947b141ad835a4c823e4c1f30bad046e0a8811a8bf3190449345cf8f5a06fc93c442d8bf210b22cbc1f1002905e6237956912ba4bac25c85df0cc215e43cf85cf00c620544ad88e112ae56ec2cb87c907d60ffc0bc86cb09da217229ac22d0c2a028c29a48818bda56fa43dc4590c921dec0ff42ad87f60ab2179c64f05e521e6362887583e6196a431d24524ba13c4934485f8d7623ea216c3ef08590e0e65f8ce719960e0c67048478c76026431f48458ae62c2a156c6610f3e17b4156481d8a7a4092216c7a108e61de4216957d103a24e20c0c847108a21bc4458180873f17b41cf483d928a10a4174405380a6016482f471f90025442334c7cd070255843f643bd8f5a3d821b2c5df0edd07e60fc91ce80931d64024435d88ba5c72191c1a701c20c6e2b5801481c3038418d83eb0a6e1f7a18dce0f01c20c6c0fb83bc8637038419183ff0636170212ec35d036e4a5cb07968f2e42195c077825d0faa155438f940529fe18fa18dc35d07ba1224b07968f2e4203bc12087d506361552191c1f701c3069c1ee86d101c205942eb83ed0f0e06f61ae8991036e061494b960f2d1e56543138105064e1ba419198b102b619a2070c1a70da2038441387870f6606f430d87a10f5a032c1b286c5090f1ecc0de861b0dbe032c00e87a108e655a44ae92eb090e20f407483330e92542c2b286bc907b1b7c00e8ff3023e3bfc3ac80ad27fa5f0c35e860b0d09121e24380e920690d963ec880305160d8481a80a3277503860d386d107ba03840ddc47d04aa0614c2597db03760d9408295ad107a04ca070c1a70da21ecc42f868f003e0fd423a87b30c3610fc06582c101c221d418e801c90bf06f4b0781b72e42186c077879907ea10fc16088610039069e0c78401034e136624d87b2834f063c40c880d07ba10041fd868f06ba026404d819b003a1b7c26c894925361dc4a7f81a70ad61b0226cc79f11ce13620d3c61b0c921164144959d12a6069cad444d989b215c435e48598f66112c13686632b1e256c4b1894b115e122c19d87d5059219ec39196fd0e1a1cbcaaa84cc909b07dc2eb484b81b6455a41dc3ed0f0d20de1fa82430f0d20d6226957a84cf025c05382668a43148402084ca85d713dc45888f30c01003600682ea82ef00340bb4831801a281a04cc00d0131005600680148513003414446ad801a1ab2254c00d09510fc600683f090570034c1b4827801a5ff240cc00d2e750fa600683e890270034b62480d801a5bca403c00d2de91fde006971a8fe7003444747f1801a297a3f6c00d17511f860068ace8fbf00345a547d5801a2ca23e8c00d18d11f360068bb88f97003467c47b7801a36ca3d9c00d16b11ebe0068da88f4b00345b74601801a18023cbc00d19891e460068d048f1f00346a94789801a35223c3c00d1a791e160068d668f0700346cd477f801a2df23b7c00d18051d2e0068d5e8e9300346c14743801a33c239ec00d1b811cd60068ca68e6700346dc472b801a367a390c00d1b611b7e0068d868dab) (q (ReplayFast.packedGroup 6 0xd7417a800101b109fe13f87df0d3205342a984190b8109fe206840f0b8212ac2a940c9a92a0a5c22d9389017610ac3ef950112b6252c4ae8815112a11cc14b80c908b610542a9828904fe0452144c4132aaa1c3422c86490fba1dc4a91877f019211ec000838d05120b3c31f94e52b3a1e94c0597bc852f1f54131895d112a4a041ee8415080e104c2a987df0b82090cb94811481934a042158141082a101c20983930aa61f7c35680bb0b8211cc3fa864908b2256c421894b03c25554064870d0ba618fc47782e305c2159414f80b713690a2695183872f7509fe24785dd11b909e63b895bc84cb12040f583b30c4e62c2131d5370aa9091e3c598b8847311e43a2422785121b020dcc7a10f0d055e22684570c3503d616496fc80fb06e405d807d01ea0054c8781f70da103d603e80bb021a091c0ab83ab0176042c03e810d048e055c07a88a110e217bc34b982d008a4e4c24086e4828b1144225868e81eb043405d884d021a02ec03e8247028a0fc408581570e5e03d417d8871044e53a4132841b2322463429e889a81eb0fc439784650d2e60b407a85ef05f2098c165981d08360dda07ac3f10e5e53a402282ed01ea08f410086830cfe05ac3d5841b210e465c8c691950b2a09e2113c41b1fc5055e0a2810b04fe5fec140815701d204f4113898729c2434411c988484ff05142f185c92ff6033a0abc6b1019e1aca0a9c1570f2105160a9810b0a6e09fc39787a1028a0a4e16496fd0e4509fe29b810b050203a409e85330f4e1eb47f94247821a01f412380ba84f7021c7b0424783ee091cc87841b021614bc29b835507e209ec29981bf0f5a240c1d2846930de446a13dc10b0a5e077c41c8532848f1cb432a990f02160cccc79853701c21dc43d0847303be07dc00e86632b76177c29941df83ee1d22086c07d0176042c086990f01c2077c1d28247082e14dc3d087ad232e121c1a28226848f06fc12342798f421d2a123c1f7321e077c1d28279048e0904240810b0f0e0074347866308e61fd49cd895f057e205c194832b0aca03bc39d85610d7909e620284510d1d09d616687890952198caa24247821603840fb8787003a1a3c1aa866308e6555a113c1f70c35077ec8781798a6e1e840a2c1f7087d04f6085827a821b01f408680ba826b07dc360410d83ee6164360801f0512042c07485370f421eb47f98575023e02b477f407d817607d403e81b90cb610643c2847b0a9a53bc36a92c10c761e8c330866b10ce54243d6847307ca0b044ae91970f96225416b407d8b961e140dc865b017607d403e84152f761f2c3d0833d075d01f605d81b90cb607d42e5878507da042c33583550f42043416a845d00fa11e416487150fb61cf40bc8135027a0be4992835d09321a5cbd182130f5a44e41498f2e827b02ec08581b90cb607d433587850f42043403e82d508ba0b2438a83550b960fb43ed873d02f204d423c845108e61f8409e93f9008a08f434e867f2d9e5b7402d873b0b12198c3fc895b12ba2224414889530621c041da87750e3a091c3ff413d88f24b944b682ef09325f9425a8278826b0b2423c845d0c6e077c09a92e512da3fcc3b582ee826b53a49fc80452fa608f43418443027a04d41b481453059077e31b82c908f21174992835d221e60b43d84179859211e422e821705f24c941ae8499305a1a5cbd18213044e110c459886480fb19ac085810d08a207d422e87850f4211cc1aa85cb0fc21f2c3fb833d101e1d844498897057e0b14163888910d601f410b835d05ee1a5c131975312d2454a03ec45106aa0fb4c18837d05320a5c3be86f100fa077a086c5cb0cd618ec10c83430f0a1e843d6910f01964f1c7f940bb821a05e4401810d02f213343c281b90cb609d413f82d90b961b141f3833108961b5405d863a85b31b143c2841707d61b543d197c684ff1b143e5878504fe057c36a87a70cc2162439f987112ba4bac16c80a7082e613c94c81cf05e217640b7950c85b31e14c38895f10ee1f2c23585cb0fee0f9c19d96c12f5509fe3e587850e7a190c2c4873d0cc61cfc36a89310a5a15ac3db4275821a05e436284cd0372013c32d4179821a13343c281b90cb605e431d97830cd61b541f283552fda11cc330956902de25744af94850b7e225443b858901de1f2c39f8a05277d05e6bc1866b02f20cc43e5417988a20f941aa87a108e61624331873f0ff2256c4ae8829112a0c4c1da85cb04820c1420c80a729de1d3c8c9410d837202642a9810d0ffa0dd404c855302a6026431f990f0f4a117c3fe87df0d5e113c47798590b82086413f877f0ca6574c3f5870d0ee256ac446886f2bea5f2c3ea410d81321f7c0dc85530f6611ac070810d0d5a112c215958f12ba258c44a88af091605e431f83db0e2612042e087ad05ae1abc231841705b2016cbe182e10efe3ffc13a876701d10b6604c87550fc61cb48ff80e911de40a216bc35510ce0ed415f82db048257fc02d417981321ecc3ef86ad08960384235842b2b1e256c444872f02f21abc1aa8351063e194c3bf41798e5e02643d987df0d5a112c070846b0856563c4b188af091605e4c5b85c110b215520bcc0992ee21dfc397842b0ee20e2cadd885b0bea2284476829e821b0264086892f0fd218d4329877f0ee205e2086c0990f66112c07087df0c7e04343bf890b0d5e) (ReplayFast.packedGroup 6 0x32c3dc8783000202e4a77840f05ca166409c834304321e8c887986b22190a2612f80cb2b3e253c4a8888b10de0934a77859884ff1ff413f880100fa192422c81390e5607fcbc188b884bf000412f427faa820a24150800104be0e74178872b2b3a2524942974704fe09ac1b180c885135504395990f05e209fc06483632f0609ac03a828484ff0bc416681850002097c20784772ac209ac0dd97bb03ae166414283d10686278a13ac79f0ff1098ebd0970e84bb1e7c299404f809e09d4aa0813903ee098c12e87a107d611bc24185330f5a55a44b188af009e19942ce956b0ff62c3490185932e2a120459042638ae6013e131827f09060a2409c838f009d0a2604c825c84f32b8c1568b3084bb09e412e826383ee0a7a12ec27908de120c018844b03ee2d9c324826316c25a742b3875916ba09742998af72fc607fc1748b310ee262dc5864263aa4a2524942826284f315cc13c827f83e6196213cc2e70906200c3d083eb074e09743d682590b31098ea818b5e84bb09746d0844d0e56120c299846f07fe53d466d833b091622a494295371b25097623783ff2ad2258c457871304ba0bc412f844d077624341358347053e0cc413a425d84ea55042b9825d2b22256c4a5813907ce113447483472aaa4ae438682630ae62cc213ac1f3002a15ac94f4263868e0d0413684830ae62c34c648567052509760fb8b6684931754b2e41db89be1a2c34481da847b3bfc2e38eea842b03340658c9683b74c5400880130ebd072e31486788347068c1fe83f70d1d068e2eb83f30be1067e0cf86a702a21dba0cfc1470d4104e609c85730f1104e609c8d330f122d040f88bcd0d1a352c23d88010db2159c24a969d18f2350467e95c71a8904e60fb8b40821b02641b188030ad600542b8832308fa040c309967d23da1f240f383ad078a08544d2875129b61c5a06dc099100502ee3bd92b9129e205405d87cd073e112205dc0db01764ae44a49285021a1e5c4a788e3297610c42078991089226244958742821b540c22040dba572252494288bb2ad2112205dc7d50ef60dac0f887cd25722524942803700021f44065844900021f443ec87d50882540c3cb847f030a103cbf794bb2c1e14442d884312dfe4ebc1ea84a10aca0f4480a826a809b172c1fc866a8003605c000854d009a1a6cbc185f10176274409c85da8177605c000854d009a1a6cbc185f10bca11d4c88810c809b1174a5d80db00021534c0b804d05921c8c2b2875912dd0136c0b80010d3602342a6804d0af6076c3cb865f0e7e03c419e83d3057e5e0cc1a80ba809b000402698170d3604e6239810dafc601f2026d7830f22605c000869b08f6023422e84732a121e9c4ae8895021a0f1c24882c907ba04e40f5862b08860d4c02683b4827311ec22e849107ba605c000869b02de150c026c2410099043619e82432e860d9a06dc0db322211ec0399783050a605c000869b06ce13443c887a70eb61eb4379923881b71174a5d981700021534bc1869b021a1ff406d410d811a0f840868303067a090c25187ad037e454a086c47b000a1a6c22e810d05921c8c22181070ea6003c459800b0fcd0436220826b0bd21e8c04386f309a21f3c30b850081b71e243c284530c9217a41844001af060004024c47b25890006c0b845d00920b24000875905f100060248419302e1234c8880db0ea60004164845d2dba19fc22184b50479036e0249817009b1d4c0074049b2221064c0b848d08ba012406d804d00020bb411e86830246110c1b481392909013602480db302e11740918759069a0be2024d81708ba01243ac82fc8093644403e9817083212341ee80490bb2072c2b8875905f653a430581bf2e2a189c30f82790b790126165991100fa1924c0b8049038215c43ac875b0346067c17d804d0d520a143c4832104d50126c0b845d021a002c003809f00920742086d911059610f4c0b8419091a0f742b887590eb6067c17d94e9021a080e0929484821b06fc04c86a90a1222e413a40bb81761e1206cd56500e102ee3c888c50af5023606487b301c2112c08680bb01b218fc7078263252e1214315808d0d5e4a9412e8388811b1ecc08a956912b64a5c32b861f2c1e112cbf1808d099a1dfc23280fb04922284bd0872f063e080c1a9957e84930614b07847f020a041c01c80e30c0e073c34a896a81b303243d9824901b1098e07087b3121a0452124c2d50176043406487b30896038408a890d07b60d040dd85c08177043406480bb0d5a03843ec8324821b0924064810d083617043d987df08d6112c07086ad0856563c03e895b12c6252c457955509161c4c38688a10c7e19ec149410d849203243d986ad0856563c707895b082e252c35792b90219092606482490822383a124c5c10492102c13186af01921ecc2379297022a187c2d997e306821334497863e84c7092420586af0b8203243d98803085604542d9808d068222843bf863f04031cbc16482008493032470340d983e6154a064c47b01b20324962863e8193036406486af08a2092432492dd0ef625244a792851116205421595010fbe098c2e083f904320dfc21397e30229098e13187d50376154c1cf811484930364ad384cc81b30324357847b2d22133432492dd0ef625244a79285111609fc31f845d302a10ac13195010faa1f7c16483c30492))) (q (ReplayFast.packedGroup 6 0x4b04b284189831204320c5c08d0f421642086c7d904e206fc086812883131f640e681bf04e21a140944103820600f40c4818b0346159c046807d01c21f64bdd800104e21eb40df812909a246bc08f811d1eee0d6480b41e183ee162a0d1c1890ace00f404683232f7616441f283ef0d4d062e27486e28313040c08384e9007a12042b3808d00fa1f640c487530eb61d640c588032f7651ec9c4843311fe0cac269854b277a0af40c096dd0c7a178c37487a104f5062e0c487590ea6159c08184e900fa1f6401e848110065eeca3d938906b210cc195993f030218e431e97e10d6506262b38288830706fc3d68803248a13440fb801c820712049d98102826306fc1924103807a040c046807d0fb206fc3d68360820713a43718103007a1204b50808d321e4b0403e8271037e1eb409484d120ba045c8d741298af621ec1b3410389d200f408196a1011a643c13886e3037e1eb410c810d89d2184c3424103807a120408193b30119040e24093b3093503ae075840307fe0fb45e540eb910a2e2a05ac8c7119502ae018834f26421c6a044c089006100f6a7a80990b7e00f41b181bf0f5a02ac07580b50e4a15c430782210812104c4dd882b24b502d607594f5007a16fc0818129016a15c42b590bd086600c479c860b04f2529a075c0ab007a0d8c1348481020607b430f86270b7e0434094856b016a0b3c0758935038a248a05ad4f5007a0d8c2df80ab04d2040c2b88f39073208e43a88419016a5b1c075410da9ea00f41b18103090207b430f86270b7e1c942b889352cfe184c2dc85b70d7e15ac26440ab830600f6a7a8103007a0f04055960f00fa15ac08686df0f0e186c2a786c0821b16fca7a8103015615c479c80310e4a04a40868131092615443ad860b325904c62df94f5020602ac2b88f390062583c01e810d0ad61c94094848103da187c313809902be1e34c6a8803037e1eb42d591d309121b1a055c03d0782040c2df81312d8e24d40554131a9ea00f41e08099020612040f686570ad60054098821703e6026c360861b2b3a096c4a482bf08524a144a18398826315ac00a81f329ea15ac00a89f5007a0f04086809901361b7c360861b031220340984189a9ea026404d856b0d8200f41e0861b0e32055c324822702824b4c0f0413187421dc42ac81a92b7d00f608685bf29ea040c2408299052e27d40c581890ad600f400a81a305421a3c0a38131138211a483b4131a6060b24028874d065204a42b8813085430a6414fc56b04090a5e14c85bf02de53d414b82a0853353d40804297a9ea063c14f85be821b0a642df94f5021a27d414b829f82de0a7c150c6a70da2197405f8666853f07cc393868e853316fc08689f5052e24d4b638103078202ae05580ea852f0434a7a8417020104362df94f50132200c0868703084206fc3d687250ae23e6c92e80311e7213cc922410da9ea12b408640b5806204a402386130d5102ae39285bf29ea026405a80ab13ea00c479c82970be60ac430981bf0f5a218a14bc80310320a2205ac5bf00d21c942b880b4851306fcbe3428582da1a3c299879f05aa1f6403e808d0f721d2414280e9320600747078565037600c47af9315278e175c234898a850b14cc3ec807d02da02347078285037710440dd4285803a0b5406784690d821594c3780311fa21344a9e8fc884ff1aa401842798eb61aa20b6c7d902da01f210cc1f1070105b609c94951c1d04e623187d301ea102c23f96b32c1e061406198af088e042207ac7d900f903262588030809f17fc018c031009e032435e816d0c960c1c064804f0d7a05b409c8d070ba235cc10c8b4f0eb2159c6b48d6b06ae5bfc64080f50c2900c602780c90d7a05b43028219006104e602780c90d7a08640189541027235bc23982792fc635ca13cc0c9009e05b410c80310d7a09ae33286050b3905b6064804f02da35cc22c8d6f1ada190c35e877904be4a6c09c894f2a82238c2608bd682db05b4064804f1ade1af46b68219169e09ac09c87a70f5a177c13c8c810196408c2b380e884f30324027956b0d7909ae064804f04321af4aa0803082db1844064804f1ade35b432186bd2a8204e41808d0702da35cc22c825e82db03240278d6d1ade15e433086bd0c8608645a7864f08c61fec0b692f71ad635a4b43870d0f35097e3bc81fe8433013c06485730d79032610c80c90cb207c414f809905e21cacb3e825f050a22e41fd95be84bf086439580c90cb207c414f879f0c2659f404c82f10c92116423d807308b64a0ca4a84910b3204e43d683dd03fe11cc0b98543246646ec3bb89730486235210cc573043207c4064868d16ce64e40b7827104f208d622d847b0cca5d8cb50993910021c7c2ab84ba843303240a6c5670029032613f814d019211ecc0b849518d903260a680c904fe605caa0969d192604e41808c90829b032413f9379082a053468b847b0d1a1994b4e9715311a34543c985e70ae6177c1b68b30829b03249bc814d043203249bc841508320b5413f868d0ace5a743c985e70ae623ac0748541046a3f3a0a6c40f02721064064827f2d3a31241808c4a8193097c22a827f08f61254142829705120324a7797f1294e22e42cc81390866053411c888706e209aa144c27f05120a5e3ec845f1e2e01f2144c27f08f6125414282f111720a24150872b04be) (q (ReplayFast.packedGroup 6 0x80c10f9101038e15242a582fb1f86086c0549107029e440c1798f21039a07249ab820e829f087c8808207029e1412103c21f2202071c2a58206843f086c0549107060e0ba47909103039a08920e3c21b038e3c840e680a9220e087c88082e9220608969ef94ac843f086c0e38f21039a43fc054910726ae1f0c88641c78152441c179830722064404b22910d0152441c3da81c68437080c309421983460d9a107d0ff20ea44341d083790d66032c2b5808c840f3f0c0ec9074840719dc88841cba5ea0c4a003c0070995071ea9e910e81531d6c8884003a0ea000c864401983e600540fb8649089a04d40d780192a8215cc5a186052d3a057c325875b0ada1d6413c87ad03fe1dc42538c112a5d00660f98015026a55040fb801916862dacb458949250a540c5b4401983e6005409a9541035e00f41038019089a1f6424180a90706260c1dd8c50803311841128417003215bc40582c7043102a66a88dad0152369a09ac1350f1e07dc04687af007a128423587210f4615c417a81a30e7e035a09ac483026a02340e381f3020200520e3c135011a07cc1c78014826b120c09a41af835e07dc58741af8ae618720a4c149035d04b6160831c806b43b493d90c7228a04b40c88034835f083ca92417d900e175c403883a82a71d4c33c414588725fac03841398082131c32581ae81bb470c8dd82ef235d036631181ca81ab467c8d482e52365030e8ce82ef233502a6a82968a814b0704019884f282e02942b6970e814b0704019884f0cca07ac24097a1282d025e21c842f01b100ce0e081cd038e0f74028840b081e00cc05280a9011a051494b960f0a66189c07794690766027434388131176030c2978097006e1e7c00e80c701aa186c232872f05f900ce028840f006614cc205808d038207340e382f501ba2414313960f28d200749fe868703460b4206ec14507ba025e4268347121900ce028840f081600cc17385d6806704e4028840b0132025c0e682d902a61e4c415924b00660374256962a82a7014404f80fb093d04e6028840f08160bd417386de80a304e404680510382080a06ed13122f209bc8dc4051883604e404680dd0132025c04f80a9038207340e3846100a208641af98c127fa4a540a94051839a070409c808d01520264028835f1db24ff40a9c8030f5a06fc922925d05ca48a2028c139011a02a419482d90272023404f809701ba11840be805105fa037409c808d012e01440e387570eb21fbc85c40dd8272023401e8139011a02a419483dd00f65b0c06e87870c360fd441b833505b20a6c4348873062e0c64077873b013204be401801681bb07041948139011a02a404b841b07ba01ec237828902a604bc06e415381321f443e58649106a1c642b584a0825f0a24121846f00fa113424588ad10d60b6414d40dd86d602643f887850c7a1e5c22685f905820b64245858f0e9622a445588ad0f1e0d7c436894b10d6037410d929b2aaa0a7414d877305c61c44122889d025e3ef209cc32900f6042c1988153043e0d0c132861b068a5b0c1fa8837027211a4a7082b8827304e4401972c868b09941a2810302d90d1610f841a84cb087c085833104ca06e421f4265843e09921a1c21f02160cc445083e304cb099420d43338216046a132c2c903825ddc132421f8216054c19483dd0002105410f83430d6601f4229877b0666253c445881530620a1cbb0433380024ae4359421f8216023410f80cb00020704a428969037e0cca10fc07d082a00040a986b310f61cd20a9c331011a0ca43c38001082a18f40a994e10686023420a8791000218f40e083dd00fa1dec10f878f0196040c2c68969037e3f42198c1f701190ca6198841b0bae0ca405480970272200c1dc85fb0f5a157c98a81a324890cc620a85f1066201f2199c1211fe50cc62ed887b0bf50ca6241884d0119023e274808e864b13a437a431f89d21802189c4e926a5020627484dc80630204018430989f200c2183c4fb00610be627b8030810f021c018407f80fe00c217bc5eb00610bd62f4803085e713d401842f189e600c2177c4f100610bb6277803085d313b401842e589d600c2170c4d500610b6e27e803085b31bcc01841b5a62206d212fc64104bd0b5e422861a859f105c29a42cd88fe0e42134c51d04d10a060858280859742f442f42c7813e212a115c22b07290b1621884c2824304841ac40198026006204dc09b16b504e604c813885431ad4290429985e6085a0ebc47d03ad0a5e062853885231ad40d0428990621f4419d85e284f717dc01842798d3614ccae9827081eb03d44014269802a181499d425b8a56158ca554085810a00c2123d5e702db042c0b6978303ee129211cc40113b1089e24491c484434dc4b9e421980a226720b0c161048d085e04c816c83db0a4401841b58b62515c19441a389a200c205dc0bb0f95062e398838483131e7c08a41038206159401841838b160d14408413180fa1f6401e80e10261040e2b38102821b06d40868fc905be404a086c2dd05c2449a081c4e90dc6060c03e87d9020600f404681bf065d040e0c1807d007a02340818481021a4b0420988b7031613a43d686132c023e02086c7d9011a04340df896904e204a426891af023e3dda086c7ad0219060e27486e30f5a01f43ec8103007a12040c4808d030609c20c4c4e90312) (ReplayFast.packedGroup 6 0x6fc3d6805501d2084c000828a80ab603c77f4043890207ac0168025023a047c0858043037618ac30f8025021607dc14092a500a3046c397885b058a26da021c1bb090207ac30f862703ce0414083800125825f2c20781d72fde23ec9dc83cd04c21ea401d81cf01c651dc4158efc807707242c1812b013a5202016c025023a045c08f8481021600b400092c12f9609c401081e7007606ec20781d703aa00e40e988fb25f2048441595d51ffa149c810403b820606fc3d680e920463efc11e85750b8a143c80b402182fe061408181bf0f5a03a477f8fab004215d2016c025023a1204085853303ee00b40c2807d0a6e040c3ec87a3094a0b2400f872302621eb40f2988d051500b608585330902079c0838105005a046c34787d9050a1ee403e861b03be06ec100402d82b6074c0e8840b082e0142012c11d023e12043329541045a010c0f582c90db206d401287ad03c200b401d80471f023ddc7b6856d05c9009602186d92ad6120433281eb045a550408e811f021618140e281c300aa1eb4022806103ee162c02c8f611e5e0a0c01240618f5a042c138811f30461d6cbdc40598f261eb42c588bd03f1010e2b3804280af408c172900a8087042c0748665090207ac24e9541023a047c02a859d04e2010c02b81c126f2060a02bcef70b8615b498a8ef480ab07140e193790f5a14cc3cf8efe8087042c0748665090207ac1169541023a047c3d6802d9dfe15b402093fd0386402c80b82e5204500961b5802509020c0c16a82c90cf65a94230823106965ddc14996d110fa052c099931f25ae08743748f2e805303246ba40038006441403b8f2100520b6c0484029805a01dc7908003220a06cc014402d80ee3c84001910500aa015c02c90c921de440c01690ff2672441c3dd808e805b01dc790805721de016488186eb00aa432400191050f8a1efc8869335221d00a688880290eb6441a014c0770006441437787c70f7643fc88780290152000c88287c1221a1eec88787c721fe00a499990c92222018403b8f210a06440401686a30102034c83a8821072e4bd40ee8e13062644242c3853b2c621e4c7e187e50086026413c4043808615bcc16816a8053000c88287bb221e1f0488686ef00c201dc79091030a5600a41018082815309b4089408f89ce443a040c19705d501de001910500ee149c883821f00ee023c0548015033209b415290ef00ee143c88180650a4e441c28d91010d461b2c0019105064a520c48c907525224d44a018081074e05ccb3f90c8833301dc04780a9002a149c8838003220a06643dd910f07920674864419980ee023c05480150a4e441c00191050f82107c8868397035241d20a7c24b00f902a62b280778006441403b910305de0246054910680ef0f6400191050dba1b9c88387bb221d0186001910505ea17b403b9107029e1f1c87f80610406023e05680a480c3000c03b9105220e1eec88787c721fe053c2f682f50bbe01843b78015097e194404790c90b8a143c881408f80d20f240c6940b0c1901de001910505ea01dc293819880ef000c88282f5039601dc04790c90b8a440c28a8090811f023c2938f208397000c88282f50bda080a0ccc14f000644142f682f50bbe06643b78015097e194403b86db03de43240e590ff0f8a51e488641ef829e000c88282f50b8a143488141cba6620f24c1c85b480ef000c882910f2922170c8648077220506660a7809181223c820a7cf21000644142f682f50bbe441c3dd87c10f8e443c88690ff28d643bc15b957100ae018400a8b93033212fc8804113a5e655c2030c003220a044c86485c522061b9c88387c122221f1c88688b521fe4c74a35910b074e104420590ef0d9202940ee80612ae24424128869f252224641924113a20e053c001910502261b9c88180291e4202b4052821e829f000c88284e505de440a089d107000644143e087c7221a4cc487f40918052440c04882ff220102460149103000644142868308811f00a427391028053000c88282f1000644140e5802904da023c2e290c9261243bc13e946321fd023e014826d0396023c880807b000644141078091220e55c43e08563261207bc8864091811e14648804029811e440400191050052053c8864029811e440404880030052072c03d938d03a90246001983d0053072c047910100b2133c03d818f0006146410d820704b641d40148091103e4a4408987ac840f023c103910082270e9c1e781128437000c88291070436087e3e390fe8437000c882820f0b8a4324a3181ca841f063c02c808f2202072c0418207a21a000c882814f8f82053a041c003220a1afc0418587063e23c49a880810d96053a041c76301064be20e5c08f2202000c882910f0f76053e28c9106811f000c267807b095e02a42954083842e1e52001c0a9220e053c292850b0a2e3c8488191010d96016435180830006063c49080d2800702a4883814f0a4a3c8428b91010a16440c02c8083033200b4001808f10424bd48888e130cee52920ccc02d0d46034c00a88210a76072a001c14f0a4a000c7904113a80643ba001c119022606940cc8fc3000640da101c5630029020e888814f0a4a3c841018083021602a4883829521fe55c4136850b2206159400a81c50d36432408985cd206e503c8874203829e15c4101808c838f04240379938829f)))) (q (q (ReplayFast.packedGroup 6 0x14bc010807d0a6e0fc43ec8355023623341fa8837110e21cc43f801c824302340fb852f003e186c06594f9108221cc090807d0a6e1f642398355023622641fa412183ee007c30d80210376007409683f4809b023470781f7004206f420b804d08fe06dcb9081852ece1e641fa801d04825d0a026c04d0242040c0bc41c180e6068c8d741799c1e05e404641bd9c1e02340ef821703ea11640de853704be14ca0dec40b03790136707808d003e0704026838883830234707801f03ee14cc01283a3009b19ec02641b580424b0441586a482eb122403a411182da48640888f8281ab20ac30780d502ea0d9433941af8596182c13f41ab8c96180c2d685a10b5663520d4d3790119067e2a2804b0b4e637a0cec2a9065506669128197a4820bb47ca418b9e1242541769092830746948d882e5237905fe908912f245a418c7d6917482e745c41768f4482db05b41788309241905b67bc82e51edd04461769234805700ac42981108187030c8d3416b8cea16a20adc1af190505369428274804f4ddc01341498292053417782f31ef905367ba82db2459052e7bb8307241505267c2924705e248da0a1cf93247e0bb4911413d826a3df47b582f91f0904d609a921105b6486a09ac3070612491a098c1311eea3df41728f6a826304c490882f1241104c618482ed245904ae1398167117a426a08fc2ed1ec5044e3a480c90d81043636886df02921d22083d52b0b7503c63a987510e2e50ac05540ef81ea4662072c77b11b103563c9819f02ce42c203ad1a523620bb47ab400d802a159c03a865d001a1fb433383810cbe54244af887701aa1f34160873f063217f423d928310ce1a9a06ac103002901d6a4a86a7001a01d432d87ed07021dec96395370f9a0d8c04680cb2536253c4a8888b10de093414785fc80eb643c00a400d802a003432d8655105d003618d845d07020054046847b00ea4a0c2fe8491292a0034398867b0d9e1f3415f80f1067a218203ac6670d4e01d443d865c80eb00540c580750f99034e16182f10219033e80382e52035030e7a682ed2339030617882e51e9102ee06a80c305d20be48d340ad821601360228574806f02340fb8036808b011405680bb0ae215b42b280cf0182000404680e9027a034c072807d08ee103cb48804d1fc50396000808d027a03a43ec80e52dfe1ac42e489870ef653447f840e580021acc2f183f904e23f8c3cf89691fe5034e000808d0f5e18e423d969104e220f42c440cf811a03040008246808b02b405d85710ada02342b28e0f109a0394069816d08c2033c24082c92d4a14cc16696d10e4604cc0128293020e0414b6e92d70eae0ea437491c304264e4c0228f55051a000a067c08d0712033a069c08d109a00dc03e87d90666033e41b80d2806f023470780cf120a187c02880ef006d03962b685710661033e30d80cf0d81038e09a86c0815b15b42b8856501c6044c090811f0fb201f470780ad2d6e1044072960e824302340b68e0e823f038c2b2856d0ae2023409e80e9022602ec4018ff48227044c20680e30df609b405d85710ada02342b280e9027a3fac7f1811f0ea61d647f78fed0d921a7c3e387c3064a3fa47f8891f0a4a145c2858825057a3bbc7f28fe72bee06ac7d8411fafe6044e07185650ada15c404680bb027a03a43d681bf1fe5038e2b8856d01c6159404680010b2d038e071856d0ae2383a077c4250d8103960c298412f42050a071c5710ada007c04640d38d82007415983f4818300540f8808c817715942b8856d011a00842cb40a98042042c707802103e2053204ec27b0139028e7c682f91edd02760648f6681233bcc77a82e51ded020e041905320b20ba483040838106414417c905a81070b94177905481033e0c7c682ef1ef101de02c901b20220b94803405980b24014174900e80b30bbc17c9002805b3bd41748ef28053011c5c3402182160084016954100b201dc304860509b607343d69417327203bc033853303c20474ba48fff0912159c98a80930106402c0d180291af501de02c802d0042042c03b96a10ada576c131407780b201dc05693fd023a045c02c8077015a00b42b39541010215a415087ad03c2020c02b821320ae0b948334081823a045c02c8077015a00b42b3954101021eb40f08083011f023c17782e52439023e92682e9242d020e80b821320b902060fb805900ee02b4051810b005a19942ce82710ace5504010937d09924c8433f86bf2d9e5e4c0f0988d0382016c21785a506de0b7c6418c8511b6318a03bc1f700b20294010802d2a825b0c08586650b3a09c42b380771996306c066856d199a03dc9fe81a31fee09dc7ec4077805a0cf43328567187a03342ce810b04e201640108c3f01e215b407b93fd0346098c7d14061882e029202cc06100ee00b4aa0866500425c5423d805880c300b433285670b3a5504010810b0ada09c402c86d901d2018203bc02d26f25504010805880c30bd402a405982161eb408f8117023a078477f8f030182159cbd080e480ab047c08e8ef6805b008401680010216007c450402d8042042c1ed978308f65a440168339008702ec1e3402d8042042c1ed88a32f061f4435980750c7500963d387868043042c08f8117023a00940168043038a061401080010261010e0168025023a047c24081e70086042c03e87d90206) (q (ReplayFast.packedGroup 6 0x1174a53873f0ea61d6c7c34051808a15ac01c8037002a02247a2875b05b23cf2024c573007a00e401b80450ad60054044800f00060fa40f9883708423cd201dc573007a02640218573007201142b58037002a0224230803b05b2013ca53875b0c263dea01dc573007a15ac01b803b002900de2b980010132200c01b40398ad615cc00785c90abe14b401e85e5008a1cfc331953712be205c01c855a806f00f42b98001013215ac071800f008a22ec001807d02fa191c22c804901e200dc22080430f2e14b416c95030f42256c4ae88cf12962054a92955525361f3c3a1870d0ee217640af8106806f011401b93eb0e2e4ba409740498006157c2f283b90a5a198c39f95210073068c2fd4037808a02ac3ab8751006e4c8407c82fa806f01d40cc833b00d900ae990827e801f003c3a998170ae60114007802b0ad600543a9804f0c2607cc001803d27e606e492e402b8ae600ac2388100805701149f58573014e003c3a8856b008a06bc2b98048804b15ac00a80450ae600f445d807303e6007436f81770346009406b400f8056028402980370ae60264401800f0ad601141ee803902ea00740cc873f07ea04fc0aa8826807308a40229321126e12dc15e402b8142014c01b85730132200c007826d0ad60114056802b1ec6104401c82cb2642031c04080f9096d00e67ab8f7904da0b54022810b00a23dbc0e282e91e3a3e3403182a72caa05ca015c573008a003c01b80991006014c05080ad04da0b5406a80cb05da00ac183803881ab028401b85730ad60114165804980920402065c26d021601d4026920d2c520bcc8b582a7243d031e2c385ab0b5a07140df87ad006902b68fe84110b9d02860298573006e0264401856b008a005405081f300e6000c0dc92251f2a49e40d296cf03424302050c573006e15ac00a80530132200c0078045032e01ce0f9803d00db007439f83f480a715cc01b8099100615ac0078045014e049c0508015064607ec264804f0c2648648f6923505d20ac49274051808a05b490c827f00563e0a026d1e5023e4772024c0a7082e057cb418757122d00de2b9856b000200540078049081a104c04c803d0086011401b81bf0f5a184cb3e91bb24ae0c44833403788ba529c3ad87590ae600042b58045024a048c17d93210c2609fa00bc0170075003e0bd804527d6003cc8696d4801f003c2b98099007a010c2b9804527d60264045812e801f605c2b980990eb2003c09382fb00e20aac9628802801f01149f5875b2daa0aec01b804527d615cc04c800f0086013400b848d00e50136022808a806f15cc06d402b85aa09b402282ed060e0c2401b8573013215ac3ab875b00564ba49f5832d002e010c2388809002a4e7401dc1f307e900ae3ad875705aa09b402282ed060e0c2401b807b0ae6042c0cb91b1247e58a48b882a7054647949d182fb2256069c0918053005500e60859263238a48ecb1493eb230100de022810b0ea61d4492791c524761384a9e93eb25fa43a4934918120d2006c1859442803f12840648742800701b4046801f03e20034b07840f004200040c2847f292a5a4405694bb2fde09c418682410a2216c43cc88fb07a200dcbd08043275e159411f800300720504ba186390b12032c0a640399122095cc438218806f01b4046801f03e200340c2840f29760c34bf786e90f52525423f969107a2144421892970c3e189cb07804d01f606ec0b48105007200ec0ae81ce803f007c0c7806d1c1d007e03680e1011a013406a86d1252e14cc30f86570f3e0074063881b01ca186c4db801f0ee2014401b88bb0aca0bd4add40c7803a01b4299808d021a22ec1fa80c72ac214bc30d801f07110436036876d0235039604680cb2ac20a141fa40d5866201b601e806d1176026440180d5024203940f986de81cb0c8c04c81f32ad225cc362895b0dde252caaa870d0eba0114a3e8613003a068c11140d580da048406a86d080db00f4026847f075a0394036800c81cb00f404c949500860eb423f83a7021a0f7420680e50ad605443248459025a11740bc86b10d721a4c1b388d90a5a198423a81470eee1dcc4b9895b12c61bc44a588832aaa15f4386870f10aa19f410688a5057e110c11b82fc82f34b1c0a3415181321b5423a8973008a0b620a6c6490476053442040e58be2172c07285fa821b00f404c9495008611fc962810d0ad604b20a6d285028d04b6324814712b6252c096414788ea60aca9b87f50f3e1cca096d2dd11f1043623f8491088a4b1401e8099292a010c08586d5108e19acba3814712b6210c2b587b701a227c206ac29f1c1d0136026814d025a1f6406a404d825a0534a4a804d08b20a7c086414d829a0e3cbc1804c829b04b40c287d908fe0534a5d840f2fde0c342d8879310561ba40a8808d04e200848d690d70b8a06d4022860a82a3061401e826703aa15c4305414d82020132096c12d021601340a681510c7600044584151821601341ce990f0b2d0536065810b009a525423f96910daa1cf43dc866a825b0234283803d0e7a1f2c23a8643025a525436a853f0cd504b628386c510ea04861c78100809b383c026808d03be07dc090812d120a187c0a680510236186c0658284829b14cc04681df0c8614bc0a881f711760fd40a688df12b105360fb801d0e7e241432b814c825b0234090884d03ee) (ReplayFast.packedGroup 6 0x5162d192ce82833e34176921e827f16043084139801257ea099c1f315e902ce05995fa825f022c060412d83e20062094d1b31e9a0bcc8d341279f024934179923280bf017c8cf91b306123d3a092c1f111cd048e16182fb02b504861df81fd0b15047e0f08188823710640524023804604cc3eb4113a0c2138c82c40b380120044059410d821a0b9417c90aa821b429417790a08217586c169401d85f6119a001c01d0005041ea508002820b06ac001410382a6000a080d5db000503fe09c800281f7071c00140f584d2000a078c235000503be110800281b3036400140ed832a000a072ca030005038e36c800281c30ec400140df8b3a000a06dc5690005035e30a800281ab64e400140d1ad42000a065d56b0005031e9d980028187550400140c1a82e000a05fd379000502be9da8002815b19b400140ab8c0a000a053c6030005028e325800281431824001409f8cca000a04cc8010005025e2b38002811b19e400140818cee000a03ec675000501ce338800280db19bc00140638c9e000a030c64d0005017e02f919d060e3d3202fc2db05f23d2202ec0030c5618c4317862500a619e4022816a80a7014c00280030cee182429286030ac600540b38de5034a38ca029c0030cee001430485250a46158c00a862b087637940d881a503d65d8c74f8e3332ea0e5c71683c91dcd010e295827e807b030c01e80c1233500f606180c106123d2a001c00300020232001c045008607c401e80210216000c23d978300fa053c00187ad037e070409440438936042c001802101c203bc02181f70006085c03081b9065d010e0fb868f0216000c03e87870fb2192408d804280a30b6c8d440438642010a024c2550b5e0ad201ec0030cba01f41c0803d2fc21a9a01ec03d09360e0423d80030cba0054941867b0bfa1f34121833d2e8100f60018015020619a201dd21524620ba4925403985b60c2490f403781463e0a00ec7fb003900ce019808d100200640c487ad006e1b6407480ed206900de08a8661011a1cdc36c80248067023440080190db200dc01280e901a21e0408a4019822a00e45998033002a023400c8b51327205bc34682ad16e100e600c8b51011a52545a1845b006600543468b710c921164b50993900de05bc2168b6b022a192c0ff818d0ee216040ac98c10b7206b42de403380322d440198b33082a06a2019c08d2a822d0c00c8b5108e6045434697e316e10066046866509060064599853300762dc40f980152a822d0c1ef835500725fb40198b2280770814241853300322ccc237808d0cca55045a183df06aa1e9ca8480bf06f6256c4ae816f127a22540f583b509020c145914019822a006401d881b16d500ee0f98015011a0064ac8895d102a55045a183eb30861dc43fd829880332dc404681f3002a112caa08b4309060fac00c82d504e2260c4868b6b314e0d0430282cf15f100e604684d72ad62c3a01bc0df327100ae17d8025822a007e046801f1616009458397830469007e01b8b1900562c1c04686610f3e260cac88b1312b62574325894b25d6199400f87ad03e6192494d8ad90ee218140af89ff0aee15b40a9888305ea495c0c38b10806f00dc00f8b08806f00ac58384630fa602341d3846b07d61e8c33287ad2b22257444a92eb006e07cc2408ad9045a07ac0b783b709720d4c58984432d3618141158160806f120c046844b03e6243456c8af10ff60962015c02b163207cc56c80251616023400f8b09060209ac589403382de1da2015c0250a522c2a012c08d004a00ac56c845100662c6432481ff2a822c22019c68d011900ae046802b0d1a2c62015c02507f62202012c08d0ee21dec02f8b18803f007c0f98ad8803f5504046401d8c9e27ea000c5730002000c03e4001803a15cc00080450ad6007c01e810b05ae1f440ab80030c7a187431c852d0e6a197c0d183eb0bc215742ad831111d100762b9801f007a15ac012801d0d8201741fa4025807a007c2b9856b000201140018025066e13fc3d781f3002a03fc98a8721034603d48d8402588821284296944a803f00f400f85730002011401286390fa214b4a9b86630e7e257c40b855b03461cd2012c573004a007c1d3807d2b3a25444688949250a1914a1686192a01009600f85730002000c323807d0af618f42969444803f00f42b9856b0f5e0004250801f00061e3a00fd53712be21dc4ad894b0e7e02643db861d13860c6447c972f0b91005e9f5802a801f02047c1933b02d9000600b80450002003c2b9856b000600f4aef95b72d86007c01b8014803f1f240f980890f0e3c6c36f40178002003c2b98003007a128a000c01708ba529c2b98039002e007c0008125001e01143ac80af27c2521200fc01708ba15cc0008039024e003c0a292c50006107a00bc5730072049401e800f0132007c00b803302ca200c02191991362413a00bc01f001e15ac00a8039024e049401e8573008a005c01f93e1012e079a00bc2fb0e9a1d6400b401f803e15cc0018024803f15cc0018039024e08cc2308125007a003c2b580450066027c1a684c927fa0bf43a687570eb200ec00f80490912089c8d882e9234901262eb811300da20dc8b4401fa09e458c8ee91990616007a01dc09902be05f4401989f200100e62b9856b007200dc01d8003002a012402880450112090c16c85730af6))) (q (ReplayFast.packedGroup 6 0x64343ad8182806700d4019953d012e167c9fe879f05ea493490b83071f0100d604b80330b3e4ff400081150042017a019c001006600d4299811b017d00d601a80c30f5a1e7c06e40358186027c019809700421eb43cf8035008223dc04993210992016c05186bf02060bd425e92332266493492b80a5054a0b8414382df2caa45ea01ac08f00d2482c17c92388067000404f80df04e2030c3d6879f00ca049a018c2c30049007e04d871905ad002e267811d022e020c1098059019d000e04b80030142007c018800b0142053a018c0a100573ce4097401f803e02fc0e280d4803f0004299879f014264340c780f50006007c0508030800702b40e181eb0006007e06187ac800710bc21b802b105a01cc04081cd0392000405080ab003e00cc3ab803501fa000c39487950dda64fc1cd4035885e10dc0558af304161ef2019c01f005602ac03980ad0102070c00080a109021d7406080672f425c3cc20810911821614085401f885e10dc015801f0156025c0278073010200040e680bf0a6607240e180a10bb21a0c345848100664bdc3ae86fd00e209b415482af07ae0e6c3c9825d00b640d41248053069200d2029c53d245100ce3488683085e025c03980ad038600cc39c80fd0eca230c06040338eae007c04b8073015a02040e681c90002028405580cb0f7a1e4c3b2897d016500ae0398081039a072405587510e9a00ac21b842f25ee00cc3de879315e612049f840338f5a1b843d4847d27e100ae05681c303d5007e04b81c30426030200dc1f316a5003600680ab00a600340f88001001a02ac05380b7015207dc5c6808701023d5a006c061000202ac05385d9022a006c0068ad715c20ffcac882d92511006e00080a7003e022400d97fb1606025c019401f8002018401580ab014e02dc036807900d6007c79c8f7301020502035c0ab014e000405b807f284e01ac201934880ff000405580a7016e02047cd4079813e035403c406d813e018401580ab014e000405b86ef00da07ac0f4847f01161eb40ac407983d611fc21080eb077901b637780a700da13940a7406d9e72052a018c08102ad007e000811500c202ac05380b7284e038c0788097003e4344074803080d73e2ca318f5c80c300040c4800101561e7c299805383e20032015c081005500c677f8f2f05ba3d52015c097005611ec35580a7000202ac015847b017e02b42d080a30062125c21985a901aa03441e28707018a578407d4031883e02fa015c5ad0b4216ac05580a7000202dc0518533015a00c400a93210056108c210885d003616a409c80e9002a07c44c7801e8063014c0568546805700042d680ab014e02dc00a81050a250076082802b014e028c2d080ad0b5210bc9908053027200741b986811186031a00ec047003900ae05685a10b56029c0519657020e58f400495fb0b51006e04480850265001e003803100560524035801b012e002c00a401b80e602b40c781a500c2215c2d68545003616a2030d0b505e642b2005c0970156002a015c0070056050c098402b812e00aa025c0d3004900ae03080070062012c07c800126420464069802a80c35004040800700622824025c0f920260bc480e8081206100c601880070262052407c8ddd00c2012c0368f9280c33bec0ec8f0e8097067c148403980e602b431981550e821a0c262403181023e4a013c073015a131c26280090d061a043a080388037012c09b4007800e12bcc86813d01023e4c183808124c1001e04b80070b3e486c3ad9222800f006c7b5800700023df42cf80612a7a016c13c8f390b8e3c62003c0070b56056c7c7401b80f2006c04a859e803701e416d801b010a01fc01893eb22ea1b3479c859f011651f4871854b20c6494480e8315017a03ca00dc2db0dde04d49f5819327d645d479c953d0b3e022c871805b0a96418c00d8027203904d604a813482b754f49954007a62a137c33f8006826b005405584b2812b01cc056854502aa16a498a84df002662ca03cc6ef026a0204911406b80d6486c7b582f3241101ae03c830705d23dd2027c51f01250016027800500d20254040922905d24912034c08f246500160ac8095009e063c0208005000202dc058992504da01a4035906721ca45ecb1d805b02b60aac06e913305be3f320adc04f033647aa002c15926ae01040c78001010202dc402826d000a063c02080010162004cbc890c7032243b2002c081015a161c2d68005006a1b0c1b94159812a013c0ac81268297052c17482f31ed904e609c963c82b30204922808105e63e6a04ac04f249a0204934406384e2018c13c406580ca3ddc1778f8a80cb0bc416d923880af013c0c78001246605647c080b7291a0aa4157826d2376485c8bd913300ca1b5c02b885125220d6c12790670606166a02bc0b704da50a4b39805705aa5f2404a4159a4660bb490b8291034a42ca0abd229248a0bb47cd41298146018485e40f381e605c412940f384121adc41980f280a3014409441438102050a0aac0a3015a16842d44079a46e0bb47c2403d807a531c03c4153a47e488c172925482a3131c0a3405182a20bc402841519e960bbc7a7400b898a131c3418681001616140a6414f8102051a0a6c0ad00e6002401cc005299500de01b8039249e0c1c90c4147828248ec90683071ef1051631781448283050417482f31edd) (q (ReplayFast.packedGroup 6 0x39c0924005802212042178013001e002c03980810002025c0228003002a0024042801900f60304bd09393000a1d5ca45800725ee01c4012801f00ea0cdc0924005802211fc3d68001002601140018097002a002404281890009004e022802a8023025c0638017130a002c0408011008a027c0f58f3900ba025c004807b0025005e00880450016027c0f58f39018e020402e8097001201ec3ae8707002700e40a34011808a002c04f81eb1e725d8c063800f010201740018097002a0024042807b00021d4401d88c3018a1a04344870902121bf4195833f054e231c00980110796110a009d33b00990046000800b0006025c00a800f008a002404288c7013e07ac79c9763010201ec00e9975034a062a007c00b0102017404b800101720354068847b006a125c38388c3018a10cc38280fb0eba4ce4af0400b801e002c04c892c8017002c0008045012e0024007801100261d6403d8003002a14cc17b80228017000402280970012003c00880130eb2002c0018015010a06cc00b8c1100621a5c98a4017812e00240088001008a0174007801300fa027c0ed4013813e01ec04680370146000c00a80852642167c09488fd0d76012a008c045012e002404f807b0eb6004404680a326760442005c001008a025c004800f013e000c00a8085011201ec05f813300160234051880b006e0044088400b801201ec04b80450eb6002a007c09f01be01740228003012e005400480850002003c04680d901da028c3c988f526ea06cc858400f808a000c04b801500120214044807b000202643ad800f001604ca007c423083a002c04f847f03d63ce41e2804326420ada005c2bd002e0aea004c009005a000c04b8015008a000429982f700164fac371808b0042410c092400b808a000c04b8015000200b429982f7001e002404f801b014602343ac802312ce004c01f8041024600c405d800b11a5004e04f9925016207a400980ee8047027c04b80450006000402180512642008c014982d0d2e011c070818d03d1008e02a80308037005417b801b008601447b893210d760b2c85e81a300aa0b0c588401b802a0bdc4b3809300ee02ec096811d11c2032490281a30035008604f804525fa63dca384011808a6432007c0450006025c00a8001005a6434004809f0eb60234051875101be0044007859b04221da405b82b100de078ca17819d0a620082008c015018e11fc3d6805702420622004c02d013e0114001800100e600242d48011005e07a40638f39027611fc00680330ea21d5c01140338f5a000c04b8015008a000408f8004805f00f4000802d001200ec022802f0e9a00ccbd0963d0006166c040808b028d00ce001804500e6027c2d4813f012e005400096e10ed21b8c0c6853300920f24019403d80e6027c02280090b5200bc01d8003002204fc040875d007a1da40878169064e0514117403d808a0204004803b0eba4bf40018073013e16a404b80010b365e840a885a1028d00be0018045005d00ee001804500e6027c2d480010ea21d5c011802f801a1842011c0030022027c37b86f90046230438582d31201008e0018023002315fc3084009805e18b40398081005a027c04b80450006000401d81e901ae3ce402780092c364cfc3a3814d002219fc05884c9028d00260008045012e00b4040803b009e035c00180150eba57ec0048011016200f2027c001005a000c063847f016a10e405780d7013e07a404b8015008a1d443ab803d12ce4f24402830f030200944bf80b6807b02040008f571e0a3e5418881248077027c00180c511861c1cafd86910d021a243ae86fd00765b2c2cd847f0f5606247cd403b91861c243838481052e0cfc0ce82a7016a3d8a016c09f012e011400080990172034423d8497086610d4016803b006a031446187072d9657ec34086892bc21d7415386fc8077006423d8099092e10d435580e301d25fec06880b9013e000c00a808d01b2188405180ed11ea00f4bd086e3009e02dc07f82b113764dd4086803a809f3c2c774827b119100f600c8015324a131c774809d119100b623d8099092e10d421986ab013e5d8c04b800101c603a406880d50172000c00a8045005a1d44a6393392bc204242cd98412f4203140b1948b006a00f408e8090806b11ec04f8045000601cc308891d01ca0032016c47b0132125c21a86ab012e000407180e901a203540228003006a3ce4029802d016e039426d402d809e00b477c405388f6026424b843501a2035404b8045007204e4383875c809f04740f6403581d2027c00a808d01b2188405180ed009e00d410a827b00aa3d32027c59b01fe1b8c05d811d00ed00d677c8ef705de0be477a859f1de500ce3cf8004805f000c04b8596804300840f8823880431e4c09581fd117d000e0228003000200cc3ab80630066025c01080db267500860178021006900be01782f5006664343ab875b0002025c00c8001022248640a980f7103900be02782f5006664343ad8111012e00040198757055e00c40748213005e031a018c2fb0061013e080826d05ea00ccc8687510eae000404b804f055e0aa402c80e9024603344698fe9203a407c0298fda80b300cc02782a9055e09b417a990d0ea21d5c3ad86ef012e0b5417d8213030605fc08b9065022640ec029c6ff0346208a027c033321a1d6c08840358066) (ReplayFast.packedGroup 2 0x26002c0408045001201ec000814700020014008847f001e002c004807b012e011400193212c8a215c01398c513da0032000c011000a078c000800b0006025c00a800f008a0024042847f118e1204009808100f61d4400389352915001e02681992672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41291 : (runProg 6 (evenMask 217) (s41291,get4 s41291 0) p41291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h78 h79 h80 h88 h103 h104 h107 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z3310 120),(R Z6991 u64 64),(R u1 Z3 1)⟩,⟨(R u16 Z796 16),Z4315,(R Z7731 u64 64),(R u16 Z796 16)⟩,⟨(R u60 Z1432 60),(R Z5036 u107 107),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2264,Z6096,Z2264,Z2264⟩⟩,⟨⟨Z156,Z3551,Z7216,Z156⟩,⟨Z999,(R Z4532 u107 107),Z999,Z999⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5454,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2507 113),(R Z6468 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,Z3756,(R Z7502 u88 88),Z332⟩,⟨(R Z1147 u88 88),Z4794,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1843 u40 40),(R Z5590 u103 103),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2688 49),(R Z6730 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z541,Z4008,(R Z7622 u64 64),Z541⟩,⟨Z1330,(R Z4889 u107 107),Z1330,Z1330⟩,⟨(R u109 Z2116 109),(R Z5732 u107 107),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z6867,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,Z7019,(R u65 Z32 65)⟩,⟨Z906,Z4384,Z7761,Z906⟩,⟨(R Z1464 u124 124),Z5335,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),Z6192,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z179,Z3594,Z7248,Z179⟩,⟨Z1018,Z4584,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5483 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z380,Z3800,(R Z7530 u64 64),Z380⟩,⟨Z1174,Z4816,Z1174,Z1174⟩,⟨Z1860,Z5620,Z1860,Z1860⟩,⟨(R u120 Z2762 120),(R Z6794 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z574,Z4062,(R Z7647 u88 88),Z574⟩,⟨Z1357,Z4957,Z1357,Z1357⟩,⟨Z2164,(R Z5777 u107 107),Z2164,Z2164⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6891,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R Z7109 u88 88),(R u65 Z65 65)⟩,⟨Z936,Z4449,(R Z7793 u64 64),Z936⟩,⟨(R u93 Z1497 93),Z5366,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6272,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R Z7289 u64 64),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4656,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R Z5524 u103 103),Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z6636,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3863,Z7564,Z459⟩,⟨Z1212,Z4839,Z1212,Z1212⟩,⟨(R Z1946 u40 40),Z5663,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2810 u56 56),Z6815,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z599,Z4101,(R Z7675 u88 88),Z599⟩,⟨Z1389,Z4982,Z1389,Z1389⟩,⟨Z2191,Z5845,Z2191,Z2191⟩,⟨(R u60 Z3066 60),(R Z6931 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,Z7152,(R u1 Z102 1)⟩,⟨Z980,Z4494,(R Z7836 u64 64),Z980⟩,⟨(R u93 Z1531 93),Z5418,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6396,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z292,Z3708,Z7377,Z292⟩,⟨Z1111,Z4740,Z1111,Z1111⟩,⟨(R (R Z1813 u103 103) u107 107),Z5552,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2612 113),(R Z6700 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z3885,Z7586,Z505⟩,⟨(R u93 Z1287 93),Z4861,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2002 u40 40),Z5691,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2901 49),Z6837,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4273,Z7699,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1415,Z5007,Z1415,Z1415⟩,⟨Z2246,Z6020,Z2246,Z2246⟩,⟨(R Z3183 u61 61),(R Z6970 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z6996,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4328,Z7736,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1441,(R Z5045 u107 107),Z1441,Z1441⟩,⟨Z2286,Z6128,Z2286,Z2286⟩⟩,⟨⟨Z161,Z3564,(R Z7229 u88 88),Z161⟩,⟨Z1003,Z4536,Z1003,Z1003⟩,⟨(R u16 Z1623 16),(R Z5458 u107 107),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),(R Z6484 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3762,(R Z7507 u88 88),(R Z349 u103 103)⟩,⟨Z1152,Z4801,Z1152,Z1152⟩,⟨Z1848,Z5599,Z1848,Z1848⟩,⟨(R u113 Z2726 113),Z6753,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4022,Z7630,(R u79 Z550 79)⟩,⟨Z1337,Z4939,Z1337,Z1337⟩,⟨Z2140,(R Z5741 u107 107),Z2140,Z2140⟩,⟨Z2990,Z6871,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3361,Z7025,(R u1 Z37 1)⟩,⟨Z922,Z4404,(R Z7768 u64 64),Z922⟩,⟨(R u29 Z1474 29),(R Z5344 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6212,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z185,Z3614,Z7258,Z185⟩,⟨Z1025,Z4603,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5497 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6556,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3817,Z7537,(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),Z4821,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1864,(R Z5632 u107 107),Z1864,Z1864⟩,⟨(R u120 Z2771 120),Z6800,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z578 16),Z4070,(R Z7654 u88 88),(R u16 Z578 16)⟩,⟨Z1368,Z4961,Z1368,Z1368⟩,⟨Z2175,(R Z5791 u103 103),Z2175,Z2175⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z6897,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R Z7116 u88 88),(R u65 Z69 65)⟩,⟨Z954,Z4462,Z7819,Z954⟩,⟨(R u29 Z1502 29),Z5375,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6288,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z247,Z3651,(R Z7308 u88 88),Z247⟩,⟨(R u93 Z1070 93),(R Z4675 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,Z5532,Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R Z6652 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3873,(R Z7568 u88 88),(R u14 Z472 14)⟩,⟨Z1222,(R Z4843 u107 107),Z1222,Z1222⟩,⟨(R u104 Z1962 104),Z5667,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 Z2867 120),(R Z6819 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z606,Z4114,(R Z7680 u88 88),Z606⟩,⟨Z1396,Z4989,Z1396,Z1396⟩,⟨Z2203,Z5964,Z2203,Z2203⟩,⟨(R (R u60 Z3073 60) u64 64),Z6950,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,(R Z7162 u64 64),(R u65 Z116 65)⟩,⟨Z986,Z4508,(R Z7842 u64 64),Z986⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u16 Z2442 16),Z6412,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R Z297 u78 78),Z3718,(R Z7387 u64 64),(R Z297 u78 78)⟩,⟨Z1119,Z4744,Z1119,Z1119⟩,⟨Z1818,(R Z5559 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6714,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z509,Z3976,Z7593,Z509⟩,⟨Z1304,(R Z4868 u103 103),Z1304,Z1304⟩,⟨(R u104 Z2071 104),Z5708,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2933 113),Z6842,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4282 u103 103),Z7715,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1419,(R Z5015 u107 107),Z1419,Z1419⟩,⟨(R u60 Z2250 60),Z6040,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3206,(R Z6975 u88 88),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z7003,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4350,Z7749,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨(R (R Z2292 u107 107) u124 124),Z6148,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩⟩,⟨⟨Z165,Z3572,(R (R Z7237 u64 64) u88 88),Z165⟩,⟨Z1007,Z4556,Z1007,Z1007⟩,⟨(R (R Z1653 u80 80) u88 88),Z5466,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z356,Z3769,(R (R Z7511 u64 64) u88 88),Z356⟩,⟨Z1158,(R Z4805 u103 103),Z1158,Z1158⟩,⟨Z1852,Z5603,Z1852,Z1852⟩,⟨Z2743,Z6761,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z566 16),Z4030,(R Z7638 u88 88),(R u16 Z566 16)⟩,⟨Z1346,Z4943,Z1346,Z1346⟩,⟨Z2151,Z5759,Z2151,Z2151⟩,⟨(R Z2994 u124 124),Z6876,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R Z7030 u64 64),(R u1 Z41 1)⟩,⟨Z926,Z4424,Z7779,Z926⟩,⟨(R u93 Z1485 93),Z5350,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6228,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z189,Z3620,Z7275,Z189⟩,⟨Z1035,(R (R Z4627 u103 103) u107 107),Z1035,Z1035⟩,⟨Z1723,Z5512,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6576,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3823,Z7549,(R u1 Z421 1)⟩,⟨(R Z1199 u88 88),Z4828,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z1886 45),Z5645,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2776 120),(R Z6805 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4080,(R (R Z7659 u64 64) u88 88),(R u16 Z582 16)⟩,⟨Z1378,Z4968,Z1378,Z1378⟩,⟨Z2180,(R Z5802 u107 107),Z2180,Z2180⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z6905 u88 88),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z7128,Z88⟩,⟨Z960,Z4472,Z7823,Z960⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5383,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2360 109),Z6360,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3675,Z7323,(R u14 Z267 14)⟩,⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1770,(R Z5536 u107 107),Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z6668,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3877,(R Z7575 u88 88),(R u14 Z478 14)⟩,⟨(R Z1227 u56 56),Z4850,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1969,(R Z5674 u107 107),Z1969,Z1969⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6824 u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4256,(R (R Z7686 u64 64) u88 88),(R Z613 u80 80)⟩,⟨Z1407,(R Z4996 u107 107),Z1407,Z1407⟩,⟨Z2211,(R Z5984 u88 88),Z2211,Z2211⟩,⟨(R (R u60 Z3078 60) u64 64),Z6957,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R Z7176 u88 88),(R u65 Z126 65)⟩,⟨Z991,Z4520,(R Z7847 u64 64),Z991⟩,⟨(R u29 Z1564 29),(R Z5435 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2472 104),Z6432,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z310,Z3725,Z7490,Z310⟩,⟨Z1138,Z4784,Z1138,Z1138⟩,⟨Z1826,Z5567,Z1826,Z1826⟩,⟨(R u60 Z2637 60),Z6720,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z515,Z3994,(R Z7604 u64 64),Z515⟩,⟨Z1315,Z4874,Z1315,Z1315⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5712,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z2946,Z6849,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4292 u107 107),Z7721,(R u16 (R u14 Z788 14) 16)⟩,⟨Z1424,Z5022,Z1424,Z1424⟩,⟨(R u60 Z2254 60),Z6060,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6979 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,(R Z7008 u64 64),(R u65 Z28 65)⟩,⟨Z894,Z4370,(R Z7753 u64 64),Z894⟩,⟨Z1456,Z5328,Z1456,Z1456⟩,⟨(R u45 Z2303 45),Z6172,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z173,Z3578,Z7243,Z173⟩,⟨Z1011,(R Z4568 u107 107),Z1011,Z1011⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5475 u107 107),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3793,Z7519,(R u16 Z364 16)⟩,⟨Z1170,Z4811,Z1170,Z1170⟩,⟨(R u104 Z1856 104),Z5612,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2754,Z6774,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z570 16),Z4042,(R (R Z7642 u64 64) u88 88),(R u16 Z570 16)⟩,⟨Z1353,Z4953,Z1353,Z1353⟩,⟨Z2158,(R Z5768 u107 107),Z2158,Z2158⟩,⟨Z2999,(R Z6882 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R Z7095 u88 88),(R u1 Z45 1)⟩,⟨Z931,Z4432,Z7785,Z931⟩,⟨(R u93 Z1490 93),Z5358,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6252,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z193,Z3637,(R Z7282 u64 64),Z193⟩,⟨Z1039,(R Z4643 u103 103),Z1039,Z1039⟩,⟨Z1735,Z5519,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,Z7555,(R u65 Z446 65)⟩,⟨Z1204,(R Z4832 u107 107),Z1204,Z1204⟩,⟨(R Z1920 u103 103),Z5656,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z6809,Z2785,Z2785⟩⟩,⟨⟨Z589,(R Z4092 u103 103),(R Z7670 u88 88),Z589⟩,⟨Z1384,Z4974,Z1384,Z1384⟩,⟨Z2185,(R (R Z5823 u103 103) u107 107),Z2185,Z2185⟩,⟨(R u60 Z3056 60),Z6915,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7138,(R u1 Z92 1)⟩,⟨Z969,(R Z4490 u107 107),(R Z7829 u64 64),Z969⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5401,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2383 45),Z6380,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z283,Z3682,(R (R Z7342 u64 64) u88 88),Z283⟩,⟨Z1098,Z4736,Z1098,Z1098⟩,⟨Z1783,Z5544,Z1783,Z1783⟩,⟨(R u113 Z2602 113),Z6684,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,Z3881,Z7581,Z495⟩,⟨(R u29 Z1266 29),Z4854,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6829,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4266,Z7691,(R u16 (R u14 Z682 14) 16)⟩,⟨Z1411,Z5003,Z1411,Z1411⟩,⟨Z2242,Z6004,Z2242,Z2242⟩,⟨Z3158,Z6962,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,Z7209,(R u65 Z130 65)⟩,⟨Z995,Z4527,(R Z7851 u64 64),Z995⟩,⟨(R u93 Z1581 93),Z5444,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2484 u80 80),(R Z6448 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z325 u15 15),Z3737,Z7498,(R Z325 u15 15)⟩,⟨(R Z1143 u88 88),Z4790,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1833,Z5579,Z1833,Z1833⟩,⟨(R u120 Z2667 120),Z6725,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z533 u15 15),Z4004,Z7615,(R Z533 u15 15)⟩,⟨Z1323,(R Z4881 u103 103),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z5720,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),(R Z6855 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4296,Z7727,(R u16 (R u14 Z792 14) 16)⟩,⟨(R u60 Z1428 60),(R Z5029 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2258 60),Z6080,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6986,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3313 u124 124) u127 127),Z6992,(R u1 Z12 1)⟩,⟨(R u16 Z797 16),Z4318,(R Z7732 u64 64),(R u16 Z797 16)⟩,⟨(R u60 Z1433 60),Z5037,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2279,(R Z6100 u64 64),Z2279,Z2279⟩⟩,⟨⟨Z158,Z3559,Z7220,Z158⟩,⟨Z1000,Z4533,Z1000,Z1000⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6472 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R Z7503 u88 88),(R u79 Z334 79)⟩,⟨Z1148,Z4797,Z1148,Z1148⟩,⟨(R u104 Z1845 104),(R Z5592 u107 107),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2708 113),Z6746,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4010,Z7625,(R u79 Z543 79)⟩,⟨Z1331,(R Z4892 u107 107),Z1331,Z1331⟩,⟨(R u109 Z2128 109),Z5733,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,(R Z6868 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7020,(R u65 Z34 65)⟩,⟨Z907,(R Z4399 u107 107),(R Z7762 u64 64),Z907⟩,⟨(R Z1465 u124 124),Z5340,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),Z6196,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z181,Z3595,Z7250,Z181⟩,⟨Z1019,Z4595,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5488 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6544,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3811,Z7532,(R u104 Z383 104)⟩,⟨Z1186,Z4817,Z1186,Z1186⟩,⟨(R u104 Z1861 104),(R (R Z5626 u103 103) u107 107),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u120 Z2764 120),Z6795,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z575,Z4064,(R Z7650 u88 88),Z575⟩,⟨Z1358,(R Z4958 u103 103),Z1358,Z1358⟩,⟨Z2165,Z5781,Z2165,Z2165⟩,⟨(R u60 Z3009 60),Z6892,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7111 u88 88),(R u65 Z66 65)⟩,⟨Z941,Z4450,Z7794,Z941⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5367 u107 107),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6276,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,Z7290,(R u65 Z232 65)⟩,⟨(R u29 Z1050 29),Z4666,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1756,(R Z5526 u107 107),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6640,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3864,(R Z7565 u64 64),(R u14 Z465 14)⟩,⟨Z1213,Z4840,Z1213,Z1213⟩,⟨(R Z1948 u40 40),(R Z5664 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2817 120),Z6816,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z600,Z4102,(R Z7676 u88 88),Z600⟩,⟨Z1391,(R Z4983 u103 103),Z1391,Z1391⟩,⟨Z2197,(R Z5855 u107 107),Z2197,Z2197⟩,⟨(R u60 Z3067 60),(R Z6947 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,Z7153,(R u1 Z103 1)⟩,⟨Z983,Z4495,(R Z7839 u64 64),Z983⟩,⟨(R u93 Z1533 93),Z5420,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6400 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R Z294 u78 78),Z3710,Z7378,(R Z294 u78 78)⟩,⟨Z1114,Z4741,Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R Z5553 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3886,(R Z7587 u64 64),(R Z506 u78 78)⟩,⟨(R u93 Z1292 93),(R Z4862 u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2067 104),(R Z5693 u107 107),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2921 113),(R Z6838 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z767 79),Z4276,Z7703,(R u79 Z767 79)⟩,⟨Z1416,Z5010,Z1416,Z1416⟩,⟨Z2247,Z6024,Z2247,Z2247⟩,⟨Z3195,(R Z6971 u88 88),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z6999,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4330,Z7739,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1442,Z5049,Z1442,Z1442⟩,⟨(R (R Z2289 u107 107) u124 124),Z6132,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩⟩,⟨⟨Z162,Z3566,(R Z7231 u88 88),Z162⟩,⟨Z1004,Z4546,Z1004,Z1004⟩,⟨(R Z1628 u64 64),Z5459,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),(R Z6488 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3763,(R Z7508 u88 88),Z353⟩,⟨Z1154,Z4802,Z1154,Z1154⟩,⟨(R u104 Z1849 104),(R Z5600 u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2731,Z6757,Z2731,Z2731⟩⟩,⟨⟨(R u79 Z555 79),Z4024,(R Z7631 u64 64),(R u79 Z555 79)⟩,⟨Z1342,Z4940,Z1342,Z1342⟩,⟨Z2145,Z5745,Z2145,Z2145⟩,⟨Z2991,Z6872,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R Z7026 u64 64),(R u1 Z38 1)⟩,⟨Z923,Z4414,Z7776,Z923⟩,⟨(R u29 Z1477 29),Z5345,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6216,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z186,Z3615,Z7259,Z186⟩,⟨Z1029,Z4604,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3818,(R Z7538 u64 64),Z406⟩,⟨(R Z1196 u88 88),Z4824,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1868,Z5633,Z1868,Z1868⟩,⟨(R u120 Z2773 120),Z6801,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z579,Z4074,(R Z7655 u88 88),Z579⟩,⟨Z1369,Z4964,Z1369,Z1369⟩,⟨Z2176,(R Z5794 u103 103),Z2176,Z2176⟩,⟨(R (R Z3047 u124 124) u127 127),Z6899,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R (R Z7117 u64 64) u88 88),(R u65 Z70 65)⟩,⟨Z957,Z4464,Z7820,Z957⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5376 u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2356 109),(R Z6292 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3656,Z7311,(R u14 Z261 14)⟩,⟨(R u93 Z1076 93),(R Z4676 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,Z5533,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z475,Z3874,(R Z7571 u88 88),Z475⟩,⟨(R Z1223 u56 56),Z4844,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u104 Z1963 104),Z5670,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2868 120),(R Z6820 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z607,Z4115,(R Z7683 u88 88),Z607⟩,⟨Z1400,Z4991,Z1400,Z1400⟩,⟨Z2204,Z5968,Z2204,Z2204⟩,⟨(R (R u60 Z3074 60) u64 64),Z6952,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,Z7165,(R u65 Z117 65)⟩,⟨Z988,Z4515,Z7844,Z988⟩,⟨(R u29 Z1554 29),Z5431,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6416,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3719,Z7390,(R Z298 u78 78)⟩,⟨Z1120,(R Z4745 u107 107),Z1120,Z1120⟩,⟨Z1820,(R (R Z5560 u103 103) u107 107),Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z6715,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3986,(R Z7596 u64 64),(R Z510 u78 78)⟩,⟨Z1307,Z4869,Z1307,Z1307⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5709 u103 103),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u113 Z2934 113),Z6843,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4284 u103 103),Z7716,(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u60 Z1420 60),Z5016,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2251,Z6048,Z2251,Z2251⟩,⟨Z3207,(R Z6976 u88 88),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z7004,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4351,Z7750,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1450,Z5317,Z1450,Z1450⟩,⟨(R (R Z2293 u107 107) u124 124),Z6156,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩⟩,⟨⟨Z166,Z3574,Z7238,Z166⟩,⟨Z1008,Z4564,Z1008,Z1008⟩,⟨(R Z1654 u88 88),(R Z5467 u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z6508,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3771,Z7515,(R u16 Z358 16)⟩,⟨Z1161,Z4806,Z1161,Z1161⟩,⟨Z1853,Z5606,Z1853,Z1853⟩,⟨Z2751,Z6766,Z2751,Z2751⟩⟩,⟨⟨Z567,Z4031,(R Z7639 u88 88),Z567⟩,⟨Z1347,Z4945,Z1347,Z1347⟩,⟨Z2154,(R (R Z5762 u103 103) u107 107),Z2154,Z2154⟩,⟨(R Z2995 u124 124),(R Z6877 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R Z7035 u64 64),(R u1 Z42 1)⟩,⟨Z927,Z4426,Z7780,Z927⟩,⟨(R u93 Z1486 93),Z5352,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6232 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z190,Z3632,Z7276,Z190⟩,⟨(R Z1036 u88 88),(R (R Z4628 u103 103) u107 107),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1725,(R Z5513 u103 103),Z1725,Z1725⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3825,Z7550,(R u65 Z434 65)⟩,⟨Z1200,Z4829,Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5653,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R Z6806 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z583 16),Z4083,(R Z7667 u88 88),(R u16 Z583 16)⟩,⟨Z1380,Z4969,Z1380,Z1380⟩,⟨Z2182,Z5809,Z2182,Z2182⟩,⟨(R (R Z3051 u107 107) u127 127),Z6906,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7130,(R u1 Z89 1)⟩,⟨Z962,Z4474,Z7825,Z962⟩,⟨(R u29 Z1507 29),Z5385,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6364,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z270,Z3677,(R Z7336 u88 88),Z270⟩,⟨(R u93 Z1088 93),Z4703,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1772,Z5537,Z1772,Z1772⟩,⟨(R u49 Z2589 49),(R Z6672 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z483,Z3878,(R Z7576 u88 88),Z483⟩,⟨Z1254,(R Z4851 u103 103),Z1254,Z1254⟩,⟨Z1975,Z5675,Z1975,Z1975⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6826 u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4258,(R (R Z7687 u64 64) u88 88),(R Z614 u80 80)⟩,⟨Z1408,Z4997,Z1408,Z1408⟩,⟨Z2212,Z5988,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6958 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z7202,(R u65 Z127 65)⟩,⟨Z992,(R Z4522 u103 103),(R Z7848 u64 64),Z992⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5437 u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2473,Z6436,Z2473,Z2473⟩⟩,⟨⟨(R Z321 u15 15),Z3726,Z7494,(R Z321 u15 15)⟩,⟨Z1139,Z4785,Z1139,Z1139⟩,⟨Z1827,Z5570,Z1827,Z1827⟩,⟨(R u60 Z2648 60),Z6721,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z522,Z3998,Z7612,Z522⟩,⟨Z1317,(R Z4876 u103 103),Z1317,Z1317⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5715,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u60 Z2947 60),Z6850,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4293,(R Z7722 u64 64),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1425,(R Z5023 u107 107),Z1425,Z1425⟩,⟨Z2255,Z6064,Z2255,Z2255⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6980 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3339,Z7016,(R u65 Z29 65)⟩,⟨Z896,Z4374,Z7754,Z896⟩,⟨(R Z1461 u124 124),Z5329,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),Z6180,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z175,Z3585,Z7245,Z175⟩,⟨Z1014,Z4571,Z1014,Z1014⟩,⟨(R (R Z1658 u80 80) u88 88),Z5476,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6524,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z365,Z3794,Z7520,Z365⟩,⟨Z1171,Z4813,Z1171,Z1171⟩,⟨(R u104 Z1857 104),Z5615,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2755 u56 56),Z6777,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u16 Z571 16),Z4043,(R Z7643 u88 88),(R u16 Z571 16)⟩,⟨Z1354,Z4954,Z1354,Z1354⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6883 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,Z7100,(R u65 Z62 65)⟩,⟨Z932,(R Z4438 u103 103),(R Z7786 u64 64),Z932⟩,⟨(R u93 Z1492 93),Z5363,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6256,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z194,Z3639,Z7284,Z194⟩,⟨(R Z1040 u88 88),(R Z4651 u107 107),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1736,Z5521,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3859,(R Z7556 u64 64),(R u65 Z447 65)⟩,⟨Z1206,Z4833,Z1206,Z1206⟩,⟨Z1924,(R Z5657 u107 107),Z1924,Z1924⟩,⟨Z2787,Z6811,Z2787,Z2787⟩⟩,⟨⟨Z593,Z4096,(R Z7671 u88 88),Z593⟩,⟨Z1385,Z4977,Z1385,Z1385⟩,⟨Z2186,(R Z5830 u103 103),Z2186,Z2186⟩,⟨(R u60 Z3060 60),(R Z6916 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z7139,(R u1 Z99 1)⟩,⟨Z970,(R Z4491 u107 107),Z7830,Z970⟩,⟨(R u93 Z1527 93),(R Z5403 u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),Z6384,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z285,Z3684,Z7355,Z285⟩,⟨Z1099,Z4737,Z1099,Z1099⟩,⟨Z1788,(R Z5545 u107 107),Z1788,Z1788⟩,⟨(R u113 Z2603 113),(R Z6688 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z499,Z3882,Z7582,Z499⟩,⟨Z1278,Z4857,Z1278,Z1278⟩,⟨(R Z1998 u40 40),(R Z5685 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6830,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4268,Z7695,(R u16 (R u14 Z684 14) 16)⟩,⟨Z1412,(R Z5004 u103 103),Z1412,Z1412⟩,⟨Z2243,Z6008,Z2243,Z2243⟩,⟨(R (R Z3179 u61 61) u64 64),Z6964,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3545,Z7210,Z141⟩,⟨Z996,Z4528,(R Z7852 u64 64),Z996⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5447,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2490 49),(R Z6452 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3738,Z7499,(R u79 Z328 79)⟩,⟨(R Z1144 u88 88),(R Z4791 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1834,Z5587,Z1834,Z1834⟩,⟨(R u120 Z2673 120),Z6726,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z534 u15 15),Z4005,Z7616,(R Z534 u15 15)⟩,⟨Z1327,(R Z4883 u107 107),Z1327,Z1327⟩,⟨(R u45 Z2095 45),(R Z5725 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z2959 60),Z6863,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4306,Z7728,(R u16 (R u14 Z793 14) 16)⟩,⟨(R u60 Z1429 60),(R (R Z5030 u103 103) u107 107),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2259 60),Z6084,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3304 120),Z6987,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z6994,(R u1 Z18 1)⟩,⟨(R u16 (R Z802 u15 15) 16),Z4322,Z7734,(R u16 (R Z802 u15 15) 16)⟩,⟨Z1434,Z5040,Z1434,Z1434⟩,⟨Z2281,Z6120,Z2281,Z2281⟩⟩,⟨⟨Z159,Z3561,Z7224,Z159⟩,⟨Z1001,Z4534,Z1001,Z1001⟩,⟨(R u16 Z1614 16),(R Z5456 u103 103),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2509 113),(R Z6476 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,(R Z7505 u88 88),(R u79 Z340 79)⟩,⟨Z1149,Z4799,Z1149,Z1149⟩,⟨Z1846,Z5593,Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R Z6747 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4011,Z7628,(R u79 Z544 79)⟩,⟨Z1333,Z4896,Z1333,Z1333⟩,⟨(R Z2133 u107 107),Z5736,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2979,Z6869,Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R Z7021 u64 64),Z35⟩,⟨Z920,Z4402,(R Z7765 u64 64),Z920⟩,⟨(R u29 Z1469 29),Z5341,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6200,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z182,Z3596,Z7251,Z182⟩,⟨Z1023,(R Z4599 u107 107),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5489,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3813,Z7533,(R u104 Z386 104)⟩,⟨Z1192,Z4819,Z1192,Z1192⟩,⟨(R u104 Z1862 104),(R Z5627 u103 103),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2769,Z6797,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z576 16),Z4066,(R (R Z7651 u64 64) u88 88),(R u16 Z576 16)⟩,⟨Z1359,Z4959,Z1359,Z1359⟩,⟨Z2166,(R Z5789 u103 103),Z2166,Z2166⟩,⟨(R u63 Z3011 63),Z6895,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R Z7112 u88 88),(R u65 Z67 65)⟩,⟨Z943,Z4451,(R Z7796 u64 64),Z943⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6280,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R Z7291 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1056 29),Z4667,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1759,Z5527,Z1759,Z1759⟩,⟨Z2574,Z6644,Z2574,Z2574⟩⟩,⟨⟨(R u14 Z466 14),Z3866,(R Z7566 u64 64),(R u14 Z466 14)⟩,⟨Z1215,(R Z4841 u103 103),Z1215,Z1215⟩,⟨(R u104 Z1951 104),Z5665,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2820 120),(R Z6817 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z601,Z4103,(R (R Z7677 u64 64) u88 88),Z601⟩,⟨Z1394,(R Z4985 u107 107),Z1394,Z1394⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨(R u60 Z3068 60),Z6948,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z7154,(R u1 Z104 1)⟩,⟨Z984,Z4496,Z7840,Z984⟩,⟨(R u93 Z1535 93),Z5424,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6404 u88 88),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3715,Z7381,(R Z295 u78 78)⟩,⟨Z1116,Z4742,Z1116,Z1116⟩,⟨(R Z1815 u107 107),Z5554,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2614 113),(R Z6708 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3954,Z7588,(R Z507 u78 78)⟩,⟨(R u93 Z1293 93),Z4863,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5696 u107 107),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u113 Z2927 113),Z6839,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z768 79),Z4278,(R Z7704 u64 64),(R u79 Z768 79)⟩,⟨(R u60 Z1417 60),Z5012,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),(R Z6028 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3196,(R Z6972 u88 88),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R Z7000 u64 64),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4332,(R Z7740 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1444,Z5313,Z1444,Z1444⟩,⟨(R Z2290 u107 107),Z6136,(R Z2290 u107 107),(R Z2290 u107 107)⟩⟩,⟨⟨Z163,Z3568,(R Z7233 u88 88),Z163⟩,⟨Z1005,Z4547,Z1005,Z1005⟩,⟨Z1639,Z5464,Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z3765,(R Z7509 u88 88),Z354⟩,⟨Z1155,Z4803,Z1155,Z1155⟩,⟨(R u104 Z1850 104),Z5601,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2734,Z6758,Z2734,Z2734⟩⟩,⟨⟨(R Z562 u107 107),(R Z4027 u107 107),(R Z7633 u88 88),(R Z562 u107 107)⟩,⟨Z1344,Z4941,Z1344,Z1344⟩,⟨Z2146,(R Z5753 u103 103),Z2146,Z2146⟩,⟨Z2992,(R Z6873 u64 64),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7027,(R u1 Z39 1)⟩,⟨Z924,Z4415,Z7777,Z924⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5346 u107 107),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6220,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z187,Z3617,Z7260,Z187⟩,⟨Z1030,Z4616,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5509,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6564,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3820,Z7546,(R u1 Z408 1)⟩,⟨(R Z1197 u88 88),Z4826,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5638 u107 107),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2774 120),Z6803,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z580,Z4078,(R Z7657 u88 88),Z580⟩,⟨Z1370,Z4966,Z1370,Z1370⟩,⟨Z2177,(R Z5796 u107 107),Z2177,Z2177⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z6900 u64 64),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3470,Z7126,(R u65 Z71 65)⟩,⟨Z958,Z4470,Z7821,Z958⟩,⟨(R u29 Z1504 29),Z5377,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6352,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3658,Z7313,(R u14 Z262 14)⟩,⟨(R u93 Z1077 93),(R Z4687 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,(R Z5534 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z6660,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z476 14),Z3875,(R Z7572 u88 88),(R u14 Z476 14)⟩,⟨(R Z1224 u56 56),Z4847,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u104 Z1965 104),(R Z5672 u103 103),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6822 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z611,Z4116,(R (R Z7684 u64 64) u88 88),Z611⟩,⟨Z1401,Z4992,Z1401,Z1401⟩,⟨Z2209,Z5976,Z2209,Z2209⟩,⟨(R (R u60 Z3075 60) u64 64),Z6954,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R Z7169 u64 64),(R u65 Z118 65)⟩,⟨Z989,Z4516,(R Z7845 u64 64),Z989⟩,⟨(R u29 Z1555 29),Z5433,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 Z2466 104),Z6424,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R Z299 u78 78),Z3721,(R Z7397 u64 64),(R Z299 u78 78)⟩,⟨Z1127,Z4746,Z1127,Z1127⟩,⟨Z1821,(R Z5561 u103 103),Z1821,Z1821⟩,⟨Z2626,Z6718,Z2626,Z2626⟩⟩,⟨⟨(R Z511 u78 78),Z3988,Z7598,(R Z511 u78 78)⟩,⟨Z1309,(R Z4870 u107 107),Z1309,Z1309⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5710,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u113 Z2939 113),Z6846,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4286,(R Z7717 u64 64),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u60 Z1422 60),Z5019,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2252 60),Z6052,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3208,(R Z6977 u88 88),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,Z7006,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4352,Z7751,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1451,(R Z5321 u107 107),Z1451,Z1451⟩,⟨(R Z2294 u124 124),Z6164,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z167,Z3575,Z7239,Z167⟩,⟨Z1009,(R Z4566 u107 107),Z1009,Z1009⟩,⟨(R Z1655 u80 80),Z5468,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6512,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z359,Z3773,Z7516,Z359⟩,⟨Z1167,(R Z4807 u107 107),Z1167,Z1167⟩,⟨Z1854,Z5610,Z1854,Z1854⟩,⟨Z2752,(R Z6767 u88 88),Z2752,Z2752⟩⟩,⟨⟨Z568,Z4032,(R Z7640 u88 88),Z568⟩,⟨Z1348,Z4947,Z1348,Z1348⟩,⟨Z2156,(R Z5763 u103 103),Z2156,Z2156⟩,⟨(R Z2996 u124 124),(R Z6880 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R Z7036 u64 64),(R u1 Z43 1)⟩,⟨Z928,Z4428,(R Z7781 u64 64),Z928⟩,⟨(R u93 Z1488 93),Z5353,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6244,Z2329,Z2329⟩⟩,⟨⟨Z191,Z3633,Z7278,Z191⟩,⟨(R Z1037 u88 88),(R Z4631 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1733,(R Z5515 u107 107),Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R Z7551 u64 64),(R u65 Z440 65)⟩,⟨Z1202,(R Z4830 u103 103),Z1202,Z1202⟩,⟨(R u109 Z1906 109),Z5654,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6807,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z584 16),Z4084,(R Z7668 u88 88),(R u16 Z584 16)⟩,⟨Z1382,(R Z4971 u103 103),Z1382,Z1382⟩,⟨Z2183,(R (R Z5817 u103 103) u107 107),Z2183,Z2183⟩,⟨(R u60 Z3054 60),Z6912,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,Z7131,(R u1 Z90 1)⟩,⟨Z967,Z4475,(R Z7826 u64 64),Z967⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5392 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),Z6368,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z276,Z3679,(R Z7337 u88 88),Z276⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨Z1774,Z5540,Z1774,Z1774⟩,⟨(R u49 Z2590 49),Z6676,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z488,Z3879,(R (R Z7577 u64 64) u88 88),Z488⟩,⟨(R u29 Z1255 29),Z4852,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1989,Z5678,Z1989,Z1989⟩,⟨(R u120 Z2877 120),(R Z6827 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4260,Z7688,(R Z616 u80 80)⟩,⟨Z1409,Z5000,Z1409,Z1409⟩,⟨Z2214,Z5992,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6959 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,(R Z7203 u88 88),(R u65 Z128 65)⟩,⟨Z993,(R Z4524 u103 103),Z7849,Z993⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5438,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u104 Z2475 104),Z6440,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z322 u15 15),Z3733,Z7495,(R Z322 u15 15)⟩,⟨Z1140,Z4788,Z1140,Z1140⟩,⟨Z1828,(R Z5572 u107 107),Z1828,Z1828⟩,⟨(R Z2651 u56 56),Z6722,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z528,Z4000,Z7613,Z528⟩,⟨Z1321,(R (R Z4877 u103 103) u107 107),Z1321,Z1321⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5717 u103 103),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u60 Z2950 60),Z6851,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4294,Z7724,(R u16 (R u14 Z790 14) 16)⟩,⟨(R u60 Z1426 60),Z5024,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),Z6068,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6981 u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3341,Z7017,(R u65 Z30 65)⟩,⟨Z904,Z4378,Z7757,Z904⟩,⟨(R Z1462 u124 124),Z5330,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6184,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z176,Z3589,Z7246,Z176⟩,⟨Z1015,Z4572,Z1015,Z1015⟩,⟨Z1659,(R Z5481 u103 103),Z1659,Z1659⟩,⟨Z2522,Z6528,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z367 16),Z3795,Z7522,(R u16 Z367 16)⟩,⟨Z1172,Z4814,Z1172,Z1172⟩,⟨Z1858,(R Z5617 u103 103),Z1858,Z1858⟩,⟨(R Z2756 u56 56),(R Z6778 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u16 Z572 16),Z4044,(R Z7645 u88 88),(R u16 Z572 16)⟩,⟨Z1355,Z4955,Z1355,Z1355⟩,⟨Z2160,Z5772,Z2160,Z2160⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6887,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,(R Z7106 u64 64),(R u65 Z63 65)⟩,⟨Z933,Z4442,Z7789,Z933⟩,⟨(R u93 Z1493 93),Z5364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6260,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z7285,(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),(R Z4652 u107 107),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1737,Z5522,Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3860,Z7558,(R u65 Z452 65)⟩,⟨Z1207,Z4836,Z1207,Z1207⟩,⟨Z1943,Z5658,Z1943,Z1943⟩,⟨(R u63 Z2801 63),Z6812,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z594,(R Z4098 u107 107),(R (R Z7672 u64 64) u88 88),Z594⟩,⟨Z1386,Z4979,Z1386,Z1386⟩,⟨Z2187,(R Z5838 u107 107),Z2187,Z2187⟩,⟨(R u60 Z3061 60),(R Z6920 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7143,(R u1 Z100 1)⟩,⟨Z971,(R Z4492 u107 107),(R Z7832 u64 64),Z971⟩,⟨(R u93 Z1528 93),(R Z5406 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6388,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z286,Z3688,Z7363,Z286⟩,⟨Z1107,Z4738,Z1107,Z1107⟩,⟨Z1789,Z5546,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z500,Z3883,Z7583,Z500⟩,⟨(R u93 Z1281 93),Z4859,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1999 u40 40),(R Z5687 u107 107),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6833,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4270,(R Z7696 u64 64),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1413,Z5005,Z1413,Z1413⟩,⟨Z2244,Z6012,Z2244,Z2244⟩,⟨(R (R Z3181 u61 61) u64 64),Z6965,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z147,Z3546,Z7212,Z147⟩,⟨Z997,(R Z4530 u107 107),Z997,Z997⟩,⟨(R u93 Z1590 93),(R Z5448 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R Z6456 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z329,Z3739,(R Z7500 u64 64),Z329⟩,⟨(R Z1145 u88 88),Z4792,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1838,Z5588,Z1838,Z1838⟩,⟨(R Z2678 u124 124),Z6728,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z536,Z4006,(R Z7617 u64 64),Z536⟩,⟨Z1328,Z4884,Z1328,Z1328⟩,⟨(R u45 Z2096 45),(R (R Z5726 u103 103) u107 107),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z2961 60),Z6864,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z794 16),Z4308,(R Z7729 u64 64),(R u16 Z794 16)⟩,⟨Z1430,(R Z5031 u103 103),Z1430,Z1430⟩,⟨(R u60 Z2261 60),Z6088,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u120 Z3305 120),Z6989,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z6995,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4326,Z7735,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1440,(R Z5042 u107 107),Z1440,Z1440⟩,⟨Z2283,(R Z6124 u88 88),Z2283,Z2283⟩⟩,⟨⟨Z160,Z3563,(R Z7227 u88 88),Z160⟩,⟨Z1002,Z4535,Z1002,Z1002⟩,⟨(R u16 Z1620 16),Z5457,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2510 113),(R Z6480 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R Z7506 u88 88),(R u79 Z343 79)⟩,⟨Z1151,Z4800,Z1151,Z1151⟩,⟨Z1847,Z5598,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z6752 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z546,Z4012,(R Z7629 u64 64),Z546⟩,⟨Z1335,Z4937,Z1335,Z1335⟩,⟨Z2136,(R Z5738 u107 107),Z2136,Z2136⟩,⟨Z2989,Z6870,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,Z7024,(R u1 Z36 1)⟩,⟨Z921,Z4403,Z7766,Z921⟩,⟨(R u29 Z1473 29),Z5342,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6208,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z184,Z3613,Z7255,Z184⟩,⟨Z1024,Z4602,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5494 u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3816,Z7534,(R u104 Z392 104)⟩,⟨Z1193,(R Z4820 u107 107),Z1193,Z1193⟩,⟨(R u104 Z1863 104),(R Z5630 u103 103),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2770,Z6799,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z577 16),Z4068,(R Z7653 u88 88),(R u16 Z577 16)⟩,⟨Z1360,(R Z4960 u107 107),Z1360,Z1360⟩,⟨Z2171,(R (R Z5790 u103 103) u107 107),Z2171,Z2171⟩,⟨(R u63 Z3018 63),Z6896,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R Z7113 u88 88),(R u65 Z68 65)⟩,⟨Z945,Z4452,Z7818,Z945⟩,⟨(R u29 Z1501 29),(R Z5374 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6284,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3649,(R Z7292 u64 64),(R Z244 u77 77)⟩,⟨(R u29 Z1057 29),Z4668,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1760,Z5530,Z1760,Z1760⟩,⟨Z2575,Z6648,Z2575,Z2575⟩⟩,⟨⟨(R u14 Z471 14),Z3868,(R Z7567 u88 88),(R u14 Z471 14)⟩,⟨Z1218,Z4842,Z1218,Z1218⟩,⟨(R u104 Z1961 104),(R Z5666 u107 107),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6818 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z605,Z4104,(R Z7679 u88 88),Z605⟩,⟨Z1395,Z4986,Z1395,Z1395⟩,⟨Z2199,Z5960,Z2199,Z2199⟩,⟨(R u60 Z3072 60),Z6949,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,Z7156,(R u65 Z115 65)⟩,⟨Z985,Z4506,(R Z7841 u64 64),Z985⟩,⟨(R Z1552 u78 78),(R Z5425 u107 107),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2435,Z6408,Z2435,Z2435⟩⟩,⟨⟨Z296,Z3716,Z7386,Z296⟩,⟨Z1117,(R Z4743 u103 103),Z1117,Z1117⟩,⟨(R (R Z1817 u103 103) u107 107),Z5557,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2615 113),(R Z6712 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3974,Z7590,(R Z508 u78 78)⟩,⟨(R u93 Z1299 93),Z4866,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5700,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u113 Z2928 113),Z6841,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4280,Z7712,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1418,Z5014,Z1418,Z1418⟩,⟨Z2249,Z6036,Z2249,Z2249⟩,⟨Z3205,(R Z6973 u88 88),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z7002,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4338 u103 103),Z7748,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1445,Z5314,Z1445,Z1445⟩,⟨(R (R Z2291 u107 107) u124 124),Z6144,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩⟩,⟨⟨Z164,Z3570,(R Z7235 u88 88),Z164⟩,⟨Z1006,Z4548,Z1006,Z1006⟩,⟨Z1645,(R Z5465 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2514 113),Z6496,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3767,(R Z7510 u88 88),(R u16 Z355 16)⟩,⟨Z1156,Z4804,Z1156,Z1156⟩,⟨(R u104 Z1851 104),(R Z5602 u107 107),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2742,Z6759,Z2742,Z2742⟩⟩,⟨⟨Z565,(R Z4028 u107 107),(R Z7637 u88 88),Z565⟩,⟨Z1345,Z4942,Z1345,Z1345⟩,⟨Z2150,Z5756,Z2150,Z2150⟩,⟨(R Z2993 u124 124),Z6875,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,Z7029,(R u1 Z40 1)⟩,⟨Z925,Z4422,Z7778,Z925⟩,⟨(R u93 Z1484 93),Z5347,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6224,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z188,Z3619,Z7272,Z188⟩,⟨Z1031,(R (R Z4626 u103 103) u107 107),Z1031,Z1031⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6568 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3821,Z7547,(R u1 Z420 1)⟩,⟨(R Z1198 u88 88),Z4827,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5641 u107 107),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2775 120),Z6804,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z581,Z4079,(R Z7658 u88 88),Z581⟩,⟨Z1375,Z4967,Z1375,Z1375⟩,⟨Z2178,Z5797,Z2178,Z2178⟩,⟨(R (R Z3049 u107 107) u124 124),Z6903,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3471,(R Z7127 u64 64),Z87⟩,⟨Z959,Z4471,(R Z7822 u64 64),Z959⟩,⟨(R u29 Z1505 29),Z5380,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R Z6356 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z263,Z3672,Z7318,Z263⟩,⟨(R u93 Z1082 93),Z4701,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6664,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3876,(R Z7573 u88 88),(R u14 Z477 14)⟩,⟨(R Z1226 u56 56),Z4849,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u104 Z1966 104),Z5673,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 Z2871 120),(R Z6823 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4254,(R Z7685 u88 88),(R Z612 u80 80)⟩,⟨Z1406,Z4993,Z1406,Z1406⟩,⟨Z2210,Z5980,Z2210,Z2210⟩,⟨(R (R u60 Z3077 60) u64 64),Z6956,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R Z7172 u64 64),(R u65 Z125 65)⟩,⟨Z990,Z4518,Z7846,Z990⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5434,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u104 Z2469 104),Z6428,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z300,Z3722,(R Z7489 u88 88),Z300⟩,⟨Z1128,Z4749,Z1128,Z1128⟩,⟨Z1822,(R Z5566 u107 107),Z1822,Z1822⟩,⟨Z2628,(R Z6719 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z512,Z3990,Z7599,Z512⟩,⟨Z1310,Z4871,Z1310,Z1310⟩,⟨(R u104 Z2074 104),(R Z5711 u107 107),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2942,(R Z6847 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4288,Z7720,(R u79 (R Z776 u77 77) 79)⟩,⟨(R u60 Z1423 60),(R Z5021 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2253,(R Z6056 u88 88),Z2253,Z2253⟩,⟨Z3209,(R Z6978 u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,Z7007,(R u65 Z27 65)⟩,⟨Z883,Z4362,Z7752,Z883⟩,⟨Z1453,Z5322,Z1453,Z1453⟩,⟨(R u45 Z2298 45),(R Z6168 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z172,Z3577,Z7242,Z172⟩,⟨Z1010,(R Z4567 u107 107),Z1010,Z1010⟩,⟨(R (R Z1656 u80 80) u88 88),Z5474,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3774,Z7517,(R u16 Z361 16)⟩,⟨Z1169,Z4808,Z1169,Z1169⟩,⟨(R u104 Z1855 104),(R Z5611 u107 107),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2753,Z6770,Z2753,Z2753⟩⟩,⟨⟨Z569,Z4041,(R Z7641 u88 88),Z569⟩,⟨Z1349,Z4952,Z1349,Z1349⟩,⟨Z2157,(R Z5766 u103 103),Z2157,Z2157⟩,⟨(R Z2998 u124 124),Z6881,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,(R Z7083 u88 88),(R u1 Z44 1)⟩,⟨Z930,Z4430,Z7782,Z930⟩,⟨(R u93 Z1489 93),(R Z5357 u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z6248 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z192,Z3635,Z7280,Z192⟩,⟨(R Z1038 u88 88),(R Z4632 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1734,Z5516,Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,Z7554,(R u65 Z441 65)⟩,⟨Z1203,Z4831,Z1203,Z1203⟩,⟨(R u109 Z1917 109),(R Z5655 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z6808,Z2780,Z2780⟩⟩,⟨⟨Z585,Z4088,(R Z7669 u88 88),Z585⟩,⟨Z1383,(R Z4973 u107 107),Z1383,Z1383⟩,⟨Z2184,(R Z5821 u103 103),Z2184,Z2184⟩,⟨(R u60 Z3055 60),Z6914,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7135,(R u1 Z91 1)⟩,⟨Z968,Z4476,Z7828,Z968⟩,⟨(R u29 Z1509 29),(R Z5397 u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6376,Z2382,Z2382⟩⟩,⟨⟨Z277,Z3680,(R Z7340 u88 88),Z277⟩,⟨Z1096,Z4735,Z1096,Z1096⟩,⟨Z1782,(R Z5543 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2591 49),Z6680,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z489,Z3880,Z7578,Z489⟩,⟨(R u29 Z1261 29),(R Z4853 u107 107),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1994,(R (R Z5681 u103 103) u107 107),Z1994,Z1994⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z6828 u64 64) u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4262,Z7690,(R Z617 u80 80)⟩,⟨Z1410,Z5002,Z1410,Z1410⟩,⟨Z2215,Z5996,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6961,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z7204,(R u65 Z129 65)⟩,⟨Z994,Z4526,(R Z7850 u64 64),Z994⟩,⟨(R u93 Z1580 93),Z5443,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2478 104),Z6444,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z323,Z3735,Z7496,Z323⟩,⟨(R Z1142 u88 88),Z4789,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1832,(R Z5575 u107 107),Z1832,Z1832⟩,⟨(R u120 Z2661 120),Z6724,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z532,Z4002,Z7614,Z532⟩,⟨Z1322,(R Z4878 u103 103),Z1322,Z1322⟩,⟨Z2083,(R Z5719 u107 107),Z2083,Z2083⟩,⟨(R u60 Z2957 60),Z6854,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4295,Z7725,(R u16 (R u14 Z791 14) 16)⟩,⟨Z1427,Z5027,Z1427,Z1427⟩,⟨Z2257,Z6076,Z2257,Z2257⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6983,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3351,Z7018,(R u65 Z31 65)⟩,⟨Z905,Z4382,(R Z7758 u64 64),Z905⟩,⟨(R Z1463 u124 124),(R Z5334 u107 107),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2313 109),(R Z6188 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3591,(R Z7247 u64 64),Z178⟩,⟨Z1017,Z4583,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5482 u103 103) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6532 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3799,Z7524,(R u16 Z370 16)⟩,⟨Z1173,Z4815,Z1173,Z1173⟩,⟨Z1859,(R Z5619 u107 107),Z1859,Z1859⟩,⟨(R Z2757 u56 56),Z6793,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z573,Z4058,(R Z7646 u88 88),Z573⟩,⟨Z1356,Z4956,Z1356,Z1356⟩,⟨Z2162,(R Z5774 u107 107),Z2162,Z2162⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6888,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R Z7108 u88 88),(R u65 Z64 65)⟩,⟨Z934,Z4444,(R Z7790 u64 64),Z934⟩,⟨(R u93 Z1495 93),(R Z5365 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6268,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z218 u13 13),Z3642,(R Z7286 u64 64),(R Z218 u13 13)⟩,⟨Z1042,Z4654,Z1042,Z1042⟩,⟨Z1749,Z5523,Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z6632,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3861,Z7559,(R Z455 u77 77)⟩,⟨Z1209,Z4838,Z1209,Z1209⟩,⟨(R Z1945 u40 40),Z5661,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2807 63),Z6813,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z595,(R Z4099 u107 107),(R Z7673 u88 88),Z595⟩,⟨Z1388,Z4980,Z1388,Z1388⟩,⟨Z2188,(R Z5841 u107 107),Z2188,Z2188⟩,⟨(R u60 Z3062 60),Z6930,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R Z7144 u64 64),(R u1 Z101 1)⟩,⟨Z979,Z4493,Z7835,Z979⟩,⟨(R u93 Z1530 93),Z5410,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2393 45),Z6392,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z289,Z3707,Z7364,Z289⟩,⟨Z1108,Z4739,Z1108,Z1108⟩,⟨(R (R Z1812 u103 103) u107 107),Z5549,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z501,Z3884,Z7585,Z501⟩,⟨(R u93 Z1286 93),(R Z4860 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2001 u40 40),Z5688,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2895 49),Z6834,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4272,Z7698,(R u16 (R u14 Z686 14) 16)⟩,⟨Z1414,(R Z5006 u107 107),Z1414,Z1414⟩,⟨(R u60 Z2245 60),Z6016,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6966,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z150,Z3547,(R Z7214 u64 64),Z150⟩,⟨Z998,(R Z4531 u107 107),Z998,Z998⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5449,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2506 113),(R Z6460 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3741,(R Z7501 u88 88),(R u79 Z331 79)⟩,⟨Z1146,(R Z4793 u107 107),Z1146,Z1146⟩,⟨(R Z1840 u40 40),Z5589,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2682 49),Z6729,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4007,Z7621,(R u79 Z539 79)⟩,⟨Z1329,Z4887,Z1329,Z1329⟩,⟨(R u109 Z2115 109),(R Z5727 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),Z6866,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z795 16),Z4314,Z7730,(R u16 Z795 16)⟩,⟨(R u60 Z1431 60),(R Z5034 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2262 60),Z6092,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3306,Z6990,Z3306,Z3306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41291 ok41291)
