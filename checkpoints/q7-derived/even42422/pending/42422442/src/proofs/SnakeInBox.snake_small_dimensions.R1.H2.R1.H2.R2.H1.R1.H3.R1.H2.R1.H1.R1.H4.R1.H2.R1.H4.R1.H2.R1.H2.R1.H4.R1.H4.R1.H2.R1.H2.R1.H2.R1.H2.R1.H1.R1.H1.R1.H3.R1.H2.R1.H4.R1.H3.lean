import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s19823 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6443139088) (lf 57349) (lf 57349)) (node (lf 3825541129) (lf 972862741193359374) (lf 3825541129) (lf 3825541129)) (node (lf 135804116066455) (lf 8560118002699601379364) (lf 135804116066455) (lf 135804116066455)) (lf 3195187)) (node (node (lf 92919001325703) (lf 7896071240443822080028) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289920812058490978322) (lf 1130512369127571492) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 778271) (lf 3252619)) (node (node (lf 99516339626131) (lf 963862685677174824) (lf 99516339626131) (lf 99516339626131)) (node (lf 11584834534455200006170) (lf 1062977065811017832) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15638241449) (lf 774708756708950046)) (node (node (lf 846763051944411276) (lf 117654187327564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 135249863294996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056435) (lf 6443073603))) (node (node (node (lf 1089541) (lf 774702703892070424) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 891797948303196180) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53332287332377) (lf 1153052360986968152) (lf 53332287332377) (lf 53332287332377)) (lf 3293509)) (node (node (lf 42334217707533) (lf 6641602572536254922782) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973625493) (lf 1130534359494672422) (lf 101716973625493) (lf 101716973625493)) (lf 1892547) (lf 3539327)) (node (node (lf 10268893331) (lf 94563637723180) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150015983770) (lf 76974940848136) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040943791) (lf 783720904101576748)) (node (node (lf 1351843) (lf 882790748243132424) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 118758396592166) (lf 57729259987013) (lf 57729259987013)) (lf 3219847) (lf 85767007469584))) (node (node (node (lf 13221601413) (lf 963853888912982040) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 1044920335768289302) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12765570287955020955674) (lf 3391835)) (node (node (lf 25840603750407) (lf 810734799982854174) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577405095) (lf 140754334187576) (lf 16577405095) (lf 16577405095)) (lf 6778560549) (lf 711652308504789016)) (node (node (lf 1253401) (lf 95663954657326) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 7305793433487435923464) (lf 12685058205) (lf 12685058205)) (lf 7852679219) (lf 95668450983982)) (node (node (lf 125906229436549) (lf 1130484879725854732) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249052438445024641036) (lf 127556503011396) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3244303) (lf 92363808899088))) (node (node (node (lf 10134560903) (lf 774704902915325980) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 16846225512) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510321749) (lf 3178857)) (node (node (lf 3422740499) (lf 774711501327269928) (lf 3422740499) (lf 3422740499)) (node (lf 4362543129) (lf 1130522267014070342) (lf 4362543129) (lf 4362543129)) (lf 7986798663) (lf 878297595318222876)) (node (node (lf 119309428007061) (lf 98962489638964) (lf 119309428007061) (lf 119309428007061)) (node (lf 1441187619047702584) (lf 135249326424076) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 974963) (lf 105558753960000)) (node (node (lf 11745419399) (lf 1071941932861472780) (lf 11745419399) (lf 11745419399)) (node (lf 102762089264516544363790356) (lf 134155988795496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3522847) (lf 95663954444304)))) (node (node (node (node (lf 1204357) (lf 6346391613663047041048) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 1062934733740933134) (lf 101716168335525) (lf 101716168335525)) (node (lf 9076798002144061472918) (lf 8560118003799113007142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506491)) (node (node (lf 92368171745412) (lf 85767544733724) (lf 92368171745412) (lf 92368171745412)) (node (lf 1466515) (lf 1107975678689460260) (lf 1466515) (lf 1466515)) (lf 1585320401457348696) (lf 3219847)) (node (node (lf 99516339626117) (lf 7895990184446622285868) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 1130537662458789992) (lf 1548443) (lf 1548443)) (lf 16040960235) (lf 86866519416862)) (node (node (lf 1302559) (lf 1130481580922486792) (lf 1302559) (lf 1302559)) (node (lf 13222035588) (lf 127553416003606) (lf 13222035588) (lf 13222035588)) (lf 208914994659388) (lf 13087014996))) (node (node (node (lf 4630585349) (lf 783709903683698712) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 1130531059751780372) (lf 11745468587) (lf 11745468587)) (lf 6510288969) (lf 3293511)) (node (node (lf 95118293049483) (lf 774706002963824670) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 882806692436803640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1990851) (lf 107213926793232)) (node (node (lf 118208171548823) (lf 94564443127852) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575901) (lf 91268592222216) (lf 4362575901) (lf 4362575901)) (lf 17248936173) (lf 864785697394393132)) (node (node (lf 1351717) (lf 1130522262853320712) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 135251071254566) (lf 57729259986953) (lf 57729259986953)) (lf 3416479) (lf 756691601501437968))) (node (node (node (lf 1105927) (lf 6346391615862070296604) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 11007123492) (lf 3154468903) (lf 3154468903)) (lf 1810587) (lf 3375457)) (node (node (lf 11745222795) (lf 7896071241543333707806) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974287270054) (lf 1130522266879852612) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15906676933) (lf 83567984271384)) (node (node (lf 31337759285257) (lf 963865983540953134) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 7969885227341442498568) (lf 4362592287) (lf 4362592287)) (lf 2007157) (lf 107214061436974)) (node (node (lf 8412526037914533249156) (lf 738675560435449868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630351) (lf 118760544075846) (lf 1630351) (lf 1630351)) (lf 3162391) (lf 783720896249823248))) (node (node (node (lf 11208351879) (lf 6641611578635998052380) (lf 11208351879) (lf 11208351879)) (node (lf 4362461229) (lf 16846274670) (lf 4362461229) (lf 4362461229)) (lf 6241820749) (lf 3178861)) (node (node (lf 15944596496403) (lf 7895990182247599030312) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416622745) (lf 1130533262130511942) (lf 12416622745) (lf 12416622745)) (lf 15638257863) (lf 85767007526940)) (node (node (lf 972878684850667656) (lf 963875879145504832) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441922748) (lf 101164599672846) (lf 140750441922748) (lf 140750441922748)) (lf 7986913385) (lf 105564055797824)) (node (node (lf 2751782949) (lf 140747891376140) (lf 2751782949) (lf 2751782949)) (node (lf 102762974726248130400518164) (lf 135255768875116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260709) (lf 963869282075574288)))) (node (node (node (node (lf 1204359) (lf 711652309108768792) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 698140415546802196) (lf 128105521160359) (lf 128105521160359)) (node (lf 5973401685) (lf 8560181070686570725444) (lf 5973401685) (lf 5973401685)) (lf 3408193)) (node (node (lf 1138699) (lf 963856088607408156) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 891803996086911014) (lf 31339638579221) (lf 31339638579221)) (lf 193520556818520) (lf 3441021)) (node (node (lf 810731505810817156) (lf 810742496564248620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564827) (lf 1130534364192292972) (lf 1564827) (lf 1564827)) (lf 7315497005) (lf 878296496611885096)) (node (node (lf 999886538786652302) (lf 10402988040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 101166076067876) (lf 1630279) (lf 1630279)) (lf 210014640652382) (lf 864774695634010128))) (node (node (node (lf 4630683653) (lf 810731500911099928) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1130537656821645332) (lf 1417261) (lf 1417261)) (lf 1777878) (lf 3457357)) (node (node (lf 94567463469188) (lf 7084333437505344225310) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857884217955877012) (lf 1130522266074546232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7852597349) (lf 105564055535632)) (node (node (lf 10671546515) (lf 810743596075876398) (lf 10671546515) (lf 10671546515)) (node (lf 499765) (lf 118756383326216) (lf 499765) (lf 499765)) (lf 2105583) (lf 107213927055404)) (node (node (lf 88255274378863047984037892) (lf 1130533257969762312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 118759604551736) (lf 57730333745161) (lf 57730333745161)) (lf 3178761) (lf 864777994168942608))) (node (node (node (lf 4764803079) (lf 711654508668895260) (lf 4764803079) (lf 4764803079)) (node (lf 7449468967) (lf 16845832248) (lf 7449468967) (lf 7449468967)) (lf 1826971) (lf 3490145)) (node (node (lf 11745353871) (lf 963857187447930910) (lf 11745353871) (lf 11745353871)) (node (lf 1107989973884518550) (lf 1130533261996294212) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 15369543845) (lf 107212585041944)) (node (node (lf 10330573028832560988168) (lf 864790090139303988) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516127) (lf 1153040260990173192) (lf 516127) (lf 516127)) (lf 7852433461) (lf 98966985932852)) (node (node (lf 10847144907794660253730) (lf 882790748511567884) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5839167571) (lf 17181491270) (lf 5839167571) (lf 5839167571)) (lf 3375389) (lf 94563637493776))) (node (node (node (lf 1122313) (lf 7084360458003596869660) (lf 1122313) (lf 1122313)) (node (lf 4362461201) (lf 16846340214) (lf 4362461201) (lf 4362461201)) (lf 6241755165) (lf 3342701)) (node (node (lf 29138736029701) (lf 810740298346299432) (lf 29138736029701) (lf 29138736029701)) (node (lf 106115288703145) (lf 1130538759688732742) (lf 106115288703145) (lf 106115288703145)) (lf 16040911015) (lf 85767544659996)) (node (node (lf 1302683) (lf 105559559340096) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 135249460641806) (lf 581699) (lf 581699)) (lf 7986815033) (lf 5637734467)) (node (node (lf 7046766631) (lf 16845488142) (lf 7046766631) (lf 7046766631)) (node (lf 65426915254295) (lf 135256305746036) (lf 65426915254295) (lf 65426915254295)) (lf 3211559) (lf 963875879145439248)))) (node (node (node (node (lf 1597579) (lf 756688305114120216) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 1130494775867523092) (lf 128104447385737) (lf 128104447385737)) (node (lf 5973401673) (lf 8560262136579375169606) (lf 5973401673) (lf 5973401673)) (lf 3178821)) (node (node (lf 7453250302387237781643) (lf 7084306415907579953182) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 1130531060959739942) (lf 64325255864341) (lf 64325255864341)) (lf 1990885) (lf 3359103)) (node (node (lf 47830836387863) (lf 864785692092792876) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056371) (lf 140754334629998) (lf 2056371) (lf 2056371)) (lf 130307833233580) (lf 864783498371137576)) (node (node (lf 303139) (lf 747682759421771784) (lf 303139) (lf 303139)) (node (lf 15503909063) (lf 134151425392676) (lf 15503909063) (lf 15503909063)) (lf 2105536) (lf 83569326358544))) (node (node (node (lf 11074084997) (lf 7896071238244798824472) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 1130504671606538262) (lf 59926403915789) (lf 59926403915789)) (lf 778333) (lf 3539285)) (node (node (lf 1171471) (lf 783713203023888414) (lf 1171471) (lf 1171471)) (node (lf 16577405107) (lf 1071957876786708536) (lf 16577405107) (lf 16577405107)) (lf 7315693637) (lf 6442737680)) (node (node (lf 118208171532423) (lf 864786791067549742) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 17180983304) (lf 12953559221) (lf 12953559221)) (lf 2105577) (lf 810743601377476654)) (node (node (lf 99517145063557) (lf 1130538755527983112) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663115) (lf 135252279214136) (lf 1663115) (lf 1663115)) (lf 3326217) (lf 86867861291024))) (node (node (node (lf 2617434119) (lf 7895963154052764991516) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 16845946950) (lf 131403384938639) (lf 131403384938639)) (lf 2056395) (lf 3195235)) (node (node (lf 1140973577) (lf 774711499716657192) (lf 1140973577) (lf 1140973577)) (node (lf 4362543157) (lf 1107993270875504708) (lf 4362543157) (lf 4362543157)) (lf 7047274535) (lf 756694358065217564)) (node (node (lf 119307280507017) (lf 98962489540660) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564847) (lf 101164465455116) (lf 1564847) (lf 1564847)) (lf 134706416615604) (lf 98962489499700)) (node (node (lf 11745435815) (lf 1044920335097200652) (lf 11745435815) (lf 11745435815)) (node (lf 48933972254741) (lf 135254426697816) (lf 48933972254741) (lf 48933972254741)) (lf 3522845) (lf 864786790262095888))) (node (node (node (lf 79791760605864921497911300) (lf 810733701276532764) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362412049) (lf 747687708499165220) (lf 4362412049) (lf 4362412049)) (lf 794719) (lf 3285391)) (node (node (lf 83417800140907063963435012) (lf 963862685005971496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516157) (lf 1130533263338471512) (lf 516157) (lf 516157)) (lf 1908841) (lf 963877533110681628)) (node (node (lf 10478164998020038606868) (lf 6443073608) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 118757188632596) (lf 1630403) (lf 1630403)) (lf 7852466233) (lf 5637767203)) (node (node (lf 2751766537) (lf 1130504671069667342) (lf 2751766537) (lf 2751766537)) (node (lf 122610110881991) (lf 8560036937906308562980) (lf 122610110881991) (lf 122610110881991)) (lf 3178801) (lf 5637767184))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117654187327504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1130522263255973902) (lf 7046897705) (lf 7046897705)) (node (lf 8191327264458147414166) (lf 9002839860469435924516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424565)) (node (node (lf 92919001325701) (lf 864776896805077020) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482931) (lf 1044925283906158628) (lf 1482931) (lf 1482931)) (lf 1827031) (lf 3424633)) (node (node (lf 86321931657349) (lf 6641611587432091074604) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564861) (lf 1130533264412213352) (lf 1564861) (lf 1564861)) (lf 128108541542568) (lf 810737553727979550)) (node (node (lf 990895282651873428) (lf 117654187327572) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681115941660810297348) (lf 17181081620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2056427) (lf 13087014988))) (node (node (node (lf 872488965) (lf 7895981166252251250712) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 972862741596012564) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 5973385289) (lf 3162439)) (node (node (lf 42334217805837) (lf 7084324430306089467934) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 1130537658029604902) (lf 134702591025317) (lf 134702591025317)) (lf 1892515) (lf 107212852920336)) (node (node (lf 118207768879251) (lf 94564443029548) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 78074452492296) (lf 1548349) (lf 1548349)) (lf 16040911023) (lf 878297596391964716)) (node (node (lf 1368227) (lf 1130511267736879112) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 127554489745446) (lf 40136939708425) (lf 40136939708425)) (lf 3293443) (lf 85767544340496))) (node (node (node (lf 11074183301) (lf 83569326784536) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 1130533258909286422) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1827037) (lf 3440987)) (node (node (lf 9961448974183116652550) (lf 7896017198347805163550) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16577405079) (lf 891820488761327684) (lf 16577405079) (lf 16577405079)) (lf 16443580645) (lf 774708756306296856)) (node (node (lf 13745439023113) (lf 95663149383726) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 7969876220142187741192) (lf 12684992669) (lf 12684992669)) (lf 16577896691) (lf 107214061273134)) (node (node (lf 6641602578041397330052) (lf 698140415009931276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124504285601153036) (lf 134153572876356) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3457297) (lf 92364614205456))) (node (node (node (lf 11208302727) (lf 774704903452196892) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 15838961772) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510321741) (lf 3211625)) (node (node (lf 10134659219) (lf 6641611585233067819048) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 1044943975603830854) (lf 3825541145) (lf 3825541145)) (lf 6912794663) (lf 810737553593761820)) (node (node (lf 119309428007049) (lf 963869282746941492) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197728441) (lf 9002749775282748817420) (lf 141300197728441) (lf 141300197728441)) (lf 974935) (lf 107215269298240)) (node (node (lf 15503581351) (lf 1098963530625744908) (lf 15503581351) (lf 15503581351)) (node (lf 102762974726248130400632852) (lf 135255500439656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178789) (lf 864790088797028368)))) (node (node (node (node (lf 1335429) (lf 6420178589958019465240) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 1071941932995690510) (lf 92919941079177) (lf 92919941079177)) (node (lf 9076798001593970114710) (lf 1153040263003439142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522875)) (node (node (lf 756688309476966532) (lf 963856087936237596) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1990835) (lf 1130504672680280102) (lf 1990835) (lf 1990835)) (lf 1585320401457348696) (lf 3375485)) (node (node (lf 6641530511650192507012) (lf 783720899605282860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056381) (lf 1130538761970434152) (lf 2056381) (lf 2056381)) (lf 9224444023324234301610) (lf 86867056287774)) (node (node (lf 10551960982613777399830) (lf 698139315229851656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125357547602052) (lf 135249997512726) (lf 125357547602052) (lf 125357547602052)) (lf 208914457788476) (lf 117654187327555))) (node (node (node (lf 2483134469) (lf 7895990173451506008088) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 1130533258775068692) (lf 11611234443) (lf 11611234443)) (lf 53332287234073) (lf 3342663)) (node (node (lf 95118293049477) (lf 7895981169550786134046) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 1130511270958104632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990819) (lf 95668450738192)) (node (node (lf 10268893319) (lf 963864884700430380) (lf 10268893319) (lf 10268893319)) (node (lf 532541) (lf 101164197019656) (lf 532541) (lf 532541)) (lf 1958125) (lf 107213927022636)) (node (node (lf 29140078370853) (lf 1044920334828765192) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 17181229094) (lf 57730333745221) (lf 57730333745221)) (lf 3449251) (lf 774706000279355408))) (node (node (node (lf 1006706695) (lf 6641539521041959993372) (lf 1006706695) (lf 1006706695)) (node (lf 3154468879) (lf 16845668388) (lf 3154468879) (lf 3154468879)) (lf 1827027) (lf 3408225)) (node (node (lf 96217938911367) (lf 864777996316704798) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974287270038) (lf 1044942876092203076) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 15906676901) (lf 83568521404440)) (node (node (lf 48929945329673) (lf 95663954755630) (lf 48929945329673) (lf 48929945329673)) (node (lf 532543) (lf 8560181037701221892104) (lf 532543) (lf 532543)) (lf 958549) (lf 864790095440904244)) (node (node (lf 8412526040113556504708) (lf 747682759690207244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1958031) (lf 127556637229126) (lf 1958031) (lf 1958031)) (lf 3211543) (lf 810742494416699408))) (node (node (node (lf 13355835527) (lf 7084333436405832597532) (lf 13355835527) (lf 13355835527)) (node (lf 3154485265) (lf 16375832692) (lf 3154485265) (lf 3154485265)) (lf 761941) (lf 3195245)) (node (node (lf 29139004465171) (lf 783718700582027304) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526441) (lf 1071965573368102982) (lf 12953526441) (lf 12953526441)) (lf 15638257831) (lf 107212853313564)) (node (node (lf 237595) (lf 105559559307328) (lf 237595) (lf 237595)) (node (lf 140750441922744) (lf 127552879132686) (lf 140750441922744) (lf 140750441922744)) (lf 7986913369) (lf 105559559266368)) (node (node (lf 22542605918217) (lf 698139315632504846) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 17181802604) (lf 1761367) (lf 1761367)) (lf 3309861) (lf 98962489376784)))) (node (node (node (node (lf 1335431) (lf 711652309645639704) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 16845537300) (lf 128104447402121) (lf 128104447402121)) (node (lf 48934106603545) (lf 1153030369411907652) (lf 48934106603545) (lf 48934106603545)) (lf 3506497)) (node (node (lf 1006739467) (lf 6346436652957855711262) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 1130512369261789222) (lf 64325255864371) (lf 64325255864371)) (lf 193520556802136) (lf 3473789)) (node (node (lf 810733705035423876) (lf 7896017206044386557996) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 2056383) (lf 1130537662727225452) (lf 2056383) (lf 2056383)) (lf 13429720636300764741676) (lf 783718705078321192)) (node (node (lf 999903581552459926) (lf 16845438984) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736542807803314182) (lf 118758262374436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 210014640521278) (lf 83567984181264))) (node (node (node (lf 4630814725) (lf 810731501447970840) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 1107970730417373204) (lf 3020201997) (lf 3020201997)) (lf 14564376728) (lf 3375445)) (node (node (lf 94568470126730) (lf 783713201681711134) (lf 94568470126730) (lf 94568470126730)) (node (lf 9002857885867424645268) (lf 1044936279022436408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7047258181) (lf 10939367440)) (node (node (lf 118208171532435) (lf 7896017207143898185774) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 127552476479496) (lf 4094009373) (lf 4094009373)) (lf 17248919785) (lf 94563637493795)) (node (node (lf 88255274414891845003001860) (lf 1071941932593037320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101460469257547055112) (lf 127555697705016) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3211529) (lf 86866519113744))) (node (node (node (lf 1543626759) (lf 7895918118056491204636) (lf 1543626759) (lf 1543626759)) (node (lf 7449468943) (lf 13154607172) (lf 7449468943) (lf 7449468943)) (lf 1728715) (lf 3514795)) (node (node (lf 783713206178758790) (lf 963857188119035934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 1071964473856475204) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 734173611149213724)) (node (node (lf 10330573028832560971784) (lf 7896071253637961613364) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581247) (lf 78074720927756) (lf 1581247) (lf 1581247)) (lf 16443654372) (lf 98961684193332)) (node (node (lf 88859811084653856798556166) (lf 1130511268005314572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134419) (lf 127557845188696) (lf 14430134419) (lf 14430134419)) (lf 3391773) (lf 963864884028997648))) (node (node (node (lf 22541666230281) (lf 810733699934355484) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362444841) (lf 2097179) (lf 4362444841) (lf 4362444841)) (lf 761885) (lf 3162479)) (node (node (lf 46732801155093) (lf 7896071247040891846696) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703129) (lf 140754334302278) (lf 106115288703129) (lf 106115288703129)) (lf 16577781959) (lf 963856087935901724)) (node (node (lf 1269907) (lf 963875879145603136) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 1153040261392826382) (lf 614467) (lf 614467)) (lf 7986683961) (lf 13086916680)) (node (node (lf 31338833174537) (lf 738675560569667598) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426780905495) (lf 17181868148) (lf 65426780905495) (lf 65426780905495)) (lf 3227943) (lf 105559559241744)))) (node (node (node (node (lf 1335443) (lf 756688306724732952) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 828747553519894548) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973401625) (lf 1153040265150922822) (lf 5973401625) (lf 5973401625)) (lf 3195205)) (node (node (lf 1155085) (lf 7895963155152276619294) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 1062940781927301158) (lf 64324987297813) (lf 64324987297813)) (lf 1876163) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 7896071249239915102252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1400987) (lf 1130538762775740532) (lf 1400987) (lf 1400987)) (lf 1957999) (lf 107213658587176)) (node (node (lf 319523) (lf 1130494775062216712) (lf 319523) (lf 319523)) (node (lf 14430036103) (lf 135250937036836) (lf 14430036103) (lf 14430036103)) (lf 3162371) (lf 774704900767711248))) (node (node (node (lf 13221568645) (lf 864774697781821464) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 882790749182656534) (lf 130303739076749) (lf 130303739076749)) (lf 761939) (lf 3424599)) (node (node (lf 17043571204107) (lf 7084360459103108497438) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819308711) (lf 1130534360702631992) (lf 12819308711) (lf 12819308711)) (lf 7315693605) (lf 6442999824)) (node (node (lf 14429708439) (lf 864786791604420654) (lf 14429708439) (lf 14429708439)) (node (lf 12953559213) (lf 9002749773083725561864) (lf 12953559213) (lf 12953559213)) (lf 140753462198504) (lf 864786796906020910)) (node (node (lf 125906229469349) (lf 140754333794312) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551710789) (lf 17181376568) (lf 59928551710789) (lf 59928551710789)) (lf 3195149) (lf 774711497837576208))) (node (node (node (lf 4764917767) (lf 756690505747988508) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 14496784472) (lf 855780147877691534) (lf 855780147877691534)) (lf 1663131) (lf 3228003)) (node (node (lf 1140957193) (lf 774711499985092648) (lf 1140957193) (lf 1140957193)) (node (lf 3825639465) (lf 1130538759554515012) (lf 3825639465) (lf 3825639465)) (lf 7986864231) (lf 774708756574732316)) (node (node (lf 119309428007063) (lf 98961684267060) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564831) (lf 127552744914956) (lf 1564831) (lf 1564831)) (lf 134706416615604) (lf 107214464090164)) (node (node (lf 96218610196615) (lf 1130531059214909452) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327403610133) (lf 17181638744) (lf 64327403610133) (lf 64327403610133)) (lf 3359007) (lf 95662343831568))) (node (node (node (lf 79791760605869319544422404) (lf 864776895194464284) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1369129474180087848) (lf 828752501791981604) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 6510338079) (lf 3309935)) (node (node (lf 83418980840614172431630340) (lf 92365419773992) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499739) (lf 1130534362850115672) (lf 499739) (lf 499739)) (lf 7047258185) (lf 89620667432988)) (node (node (lf 10478164998020038606860) (lf 117653516222536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1728707) (lf 127553281785876) (lf 1728707) (lf 1728707)) (lf 7047159865) (lf 10939433036)) (node (node (lf 7046766629) (lf 882790748645785614) (lf 7046766629) (lf 7046766629)) (node (lf 135804250415303) (lf 8781397866791225835556) (lf 135804250415303) (lf 135804250415303)) (lf 3211569) (lf 117653516156944))))) (node (node (node (node (node (lf 1106053) (lf 6641530511643681980440) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 1044920335231418382) (lf 7046766601) (lf 7046766601)) (node (lf 9076798002144061571222) (lf 1153040262869221412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359035)) (node (node (lf 756688309476966532) (lf 85767544700956) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12148170899) (lf 1062939682415673380) (lf 12148170899) (lf 12148170899)) (lf 14967038111) (lf 3449251)) (node (node (lf 99516339658901) (lf 7084333445201925619756) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548467) (lf 1071984265065775208) (lf 1548467) (lf 1548467)) (lf 7449976939) (lf 810734798842003486)) (node (node (lf 990895282651873420) (lf 698134917183275016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115943859833552900) (lf 1153055654958497812) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 208914994790492) (lf 117653516222531))) (node (node (node (lf 1409359877) (lf 774702705234247704) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962452104) (lf 1130522263658627092) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 48933972287513) (lf 3211591)) (node (node (lf 80999653353768227677749252) (lf 774706002158518302) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702591025301) (lf 1130538757541249062) (lf 134702591025301) (lf 134702591025301)) (lf 1925315) (lf 92369915805712)) (node (node (lf 87421443301511) (lf 94563637755948) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 81372987424776) (lf 4362575925) (lf 4362575925)) (lf 1958063) (lf 810742501865848876)) (node (node (lf 1400995) (lf 891797947497889800) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 129753513033766) (lf 57730333745223) (lf 57730333745223)) (lf 3326211) (lf 963856087935844368))) (node (node (node (lf 13221666949) (lf 963853888913047576) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 1071941933532561430) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1810643) (lf 3539291)) (node (node (lf 96217938911371) (lf 864777994974527518) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577257623) (lf 1130512371275055172) (lf 16577257623) (lf 16577257623)) (lf 15638241477) (lf 878300893584719896)) (node (node (lf 31337759301653) (lf 963865983540887598) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 8560172030501967134728) (lf 1564735) (lf 1564735)) (lf 16577880275) (lf 95663954444323)) (node (node (lf 8412526040113757855906) (lf 10403020812) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663175) (lf 135253084520516) (lf 1663175) (lf 1663175)) (lf 3195157) (lf 963862685005709328))) (node (node (node (lf 13355786375) (lf 7895981168451274506268) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 16846258284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 794717) (lf 3309929)) (node (node (lf 7748434236364146507923) (lf 7084333443002902364200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 1130531063107223622) (lf 12953526453) (lf 12953526453)) (lf 16040927463) (lf 864780749122306076)) (node (node (lf 828746454143238280) (lf 105558217130048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624304824) (lf 90169483231246) (lf 106115624304824) (lf 106115624304824)) (lf 16577781975) (lf 963875879145439267)) (node (node (lf 8486285992611741450374) (lf 1130537656284774412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102762974708232082422267924) (lf 17181769832) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195173) (lf 98961147199504)))) (node (node (node (node (lf 1597573) (lf 6641539518842936737816) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 1130534357884059662) (lf 128104447402149) (lf 128104447402149)) (node (lf 1777753) (lf 1153055656166457382) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 92369178402950) (lf 85768350040092) (lf 92369178402950) (lf 92369178402950)) (node (lf 1482805) (lf 882796796832153638) (lf 1482805) (lf 1482805)) (lf 1585320401457348696) (lf 3391869)) (node (node (lf 702645114753925252) (lf 7084360466799689891884) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564851) (lf 140754334580840) (lf 1564851) (lf 1564851)) (lf 1941613) (lf 86867861594142)) (node (node (lf 10551960982613777399822) (lf 1130484879457419272) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125357547602052) (lf 17181098006) (lf 125357547602052) (lf 125357547602052)) (lf 1711431637323710524) (lf 783709901133381648))) (node (node (node (lf 4630618117) (lf 783709904489005080) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 1071941933398343700) (lf 15772000427) (lf 15772000427)) (lf 6510288921) (lf 3424585)) (node (node (lf 774704907278172292) (lf 774706003769131038) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 891813891691561016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8929278100447367282850) (lf 98966985670672)) (node (node (lf 118207768879239) (lf 7084360467899201519662) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074925) (lf 107761266884616) (lf 4094074925) (lf 4094074925)) (lf 17248936169) (lf 94563100622883)) (node (node (lf 88253503491431971867082756) (lf 1130531058946473992) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 107764488110136) (lf 48933166948361) (lf 48933166948361)) (lf 3514795) (lf 783713199668314128))) (node (node (node (lf 1543577607) (lf 7084261378811794538524) (lf 1543577607) (lf 1543577607)) (node (lf 7449468971) (lf 11141341222) (lf 7449468971) (lf 7449468971)) (lf 1827019) (lf 3440993)) (node (node (lf 10671480967) (lf 86867861635102) (lf 10671480967) (lf 10671480967)) (node (lf 1107986675349635222) (lf 1130531062973005892) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 16443547845) (lf 107212584943640)) (node (node (lf 48932092846101) (lf 963865984212058158) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228243487) (lf 1153030365385375752) (lf 4228243487) (lf 4228243487)) (lf 958517) (lf 98966985834548)) (node (node (lf 1368103) (lf 828747552983023628) (lf 1368103) (lf 1368103)) (node (lf 16040648847) (lf 134153707094086) (lf 16040648847) (lf 16040648847)) (lf 3277079) (lf 864785690750451728))) (node (node (node (lf 13355901063) (lf 7895990175650529263644) (lf 13355901063) (lf 13355901063)) (node (lf 4362461225) (lf 16846323828) (lf 4362461225) (lf 4362461225)) (lf 6241820701) (lf 3244397)) (node (node (lf 29139004497941) (lf 810740296735686696) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 1130534361642156102) (lf 12953526425) (lf 12953526425)) (lf 16577847527) (lf 85767544397852)) (node (node (lf 253979) (lf 105558754033728) (lf 253979) (lf 253979)) (node (lf 140750441906360) (lf 130851414065166) (lf 140750441906360) (lf 140750441906360)) (lf 7986913337) (lf 107215269396544)) (node (node (lf 3825541159) (lf 698140415144149006) (lf 3825541159) (lf 3825541159)) (node (lf 65426915254343) (lf 135255903092846) (lf 65426915254343) (lf 65426915254343)) (lf 3326245) (lf 105558217064464)))) (node (node (node (node (lf 1597575) (lf 7895918115857467949080) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 738675560972320788) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510288983) (lf 8560262135479863541828) (lf 6510288983) (lf 6510288983)) (lf 3522881)) (node (node (lf 9597722763) (lf 6420223629252828135454) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1130522264866586662) (lf 31339638464533) (lf 31339638464533)) (lf 106994141370981130044981282) (lf 3506557)) (node (node (lf 1237015) (lf 810742497369554988) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1130537662861443182) (lf 1466539) (lf 1466539)) (lf 15906726061) (lf 810740302842593320)) (node (node (lf 999903581552459918) (lf 738675560167014408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217821732469624815622) (lf 127554355527716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 210014103650366) (lf 83568521052176))) (node (node (node (lf 9463472261) (lf 810731502253277208) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 140754333892628) (lf 7315234853) (lf 7315234853)) (lf 14564376728) (lf 3391829)) (node (node (lf 774704907278172292) (lf 783713202218582046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416606375) (lf 1130531062167699512) (lf 12416606375) (lf 12416606375)) (lf 7047258149) (lf 5637693456)) (node (node (lf 14429642899) (lf 810743596881182766) (lf 14429642899) (lf 14429642899)) (node (lf 499757) (lf 134149546344456) (lf 499757) (lf 499757)) (lf 1941737) (lf 94568939520044)) (node (node (lf 88255274414894044026257412) (lf 1130534357481406472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532535098123534344) (lf 129754720993336) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 3227913) (lf 86867055984656))) (node (node (node (lf 2617368583) (lf 711654509474201628) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 16845930564) (lf 61026049777679) (lf 61026049777679)) (lf 2056403) (lf 3539297)) (node (node (lf 9346855575561) (lf 6420241649148895789096) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953542185) (lf 1130534361507938372) (lf 35737953542185) (lf 35737953542185)) (lf 7449944167) (lf 711654507528044572)) (node (node (lf 84122774184073) (lf 864790090944610356) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 90169349013516) (lf 12953575599) (lf 12953575599)) (lf 134706416615604) (lf 107214463991860)) (node (node (lf 10847144904496058220550) (lf 891797947766325260) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 64327135158293) (lf 130856380121176) (lf 64327135158293) (lf 64327135158293)) (lf 3440925) (lf 94564442800144))) (node (node (node (lf 40133852274697) (lf 810733700471226396) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020234769) (lf 2097307) (lf 3020234769) (lf 3020234769)) (lf 1810588) (lf 3211631)) (node (node (lf 29139004465157) (lf 864783493874843688) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973658265) (lf 1044953871208480856) (lf 101716973658265) (lf 101716973658265)) (lf 16577781927) (lf 963859940924637212)) (node (node (lf 1269899) (lf 105559559405632) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 101165002326036) (lf 680003) (lf 680003)) (lf 7852597337) (lf 117660831105096)) (node (node (lf 57727112241161) (lf 747682759824424974) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151174) (lf 17181884534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309863) (lf 5637734416)))) (node (node (node (node (lf 1597587) (lf 6641602569237720039448) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 882790749048438804) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53332287332425) (lf 1153049062452035672) (lf 53332287332425) (lf 53332287332425)) (lf 3227973)) (node (node (lf 24740957921293) (lf 756691605259616286) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 1130533259983028262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1876131) (lf 3408255)) (node (node (lf 10256777027746147745798) (lf 864785692898099244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056363) (lf 140754334679156) (lf 2056363) (lf 2056363)) (lf 7449927727) (lf 92369916100648)) (node (node (lf 352291) (lf 828747552714588168) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 17181212708) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3187075) (lf 783712100156669968))) (node (node (node (lf 10000375941) (lf 83569326751768) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 1130511268676403222) (lf 846771849111306380) (lf 846771849111306380)) (lf 778323) (lf 3490135)) (node (node (lf 17043571204103) (lf 810734799177547806) (lf 17043571204103) (lf 17043571204103)) (node (lf 16577454265) (lf 1130537659237564472) (lf 16577454265) (lf 16577454265)) (lf 7852564549) (lf 13087014928)) (node (node (lf 14429642887) (lf 7896071250339426730030) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 1153011673687425032) (lf 12953559197) (lf 12953559197)) (lf 1990771) (lf 107214061240366)) (node (node (lf 99517413499013) (lf 698136016963354636) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551710733) (lf 108864805060676) (lf 59928551710733) (lf 59928551710733)) (lf 3244301) (lf 783718697226534928))) (node (node (node (lf 4765048839) (lf 6641602571436743295004) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 16846094424) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9224371956932425629850) (lf 3309923)) (node (node (lf 1224988445433233416) (lf 774711500521963560) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825639449) (lf 140750642962500) (lf 3825639449) (lf 3825639449)) (lf 7449927751) (lf 878296495806578716)) (node (node (lf 101715094446217) (lf 963869282075770932) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 129751768203276) (lf 12819226783) (lf 12819226783)) (lf 16443539636) (lf 105558217064483)) (node (node (lf 11342766215) (lf 1062934733606715404) (lf 11342766215) (lf 11342766215)) (node (lf 64327135043605) (lf 129757942218856) (lf 64327135043605) (lf 64327135043605)) (lf 3408159) (lf 95663149137936))) (node (node (node (lf 79791760605869320014209030) (lf 864776895462899740) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1369119578441187344) (lf 882795697320525860) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 778327) (lf 3342703)) (node (node (lf 86321931657363) (lf 963862685006004264) (lf 86321931657363) (lf 86321931657363)) (node (lf 516147) (lf 1130537661385048152) (lf 516147) (lf 516147)) (lf 7047028777) (lf 85768349966364)) (node (node (lf 85837127663780156267462668) (lf 6443139144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 129752305074196) (lf 1613893) (lf 1613893)) (lf 1693418338862694456) (lf 13086916684)) (node (node (lf 57728185999397) (lf 1130511268139532302) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311441649815) (lf 9002758795676143108132) (lf 119311441649815) (lf 119311441649815)) (lf 3244337) (lf 6443073552))))) (node (node (node (node (node (lf 1138821) (lf 702645111196188696) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 1130531059349127182) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076770979996205891734) (lf 1153055656032239652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391803)) (node (node (lf 83572078723204) (lf 85768350007324) (lf 83572078723204) (lf 83572078723204)) (node (lf 16308936883) (lf 1071946881670430756) (lf 16308936883) (lf 16308936883)) (lf 1826975) (lf 3187075)) (node (node (lf 99516071190661) (lf 783720898263105580) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548459) (lf 1130534363923857512) (lf 1548459) (lf 1548459)) (lf 7449960491) (lf 878307491057238046)) (node (node (lf 8117414155484147122316) (lf 1130480481410842632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15302435010) (lf 108861718052886) (lf 15302435010) (lf 15302435010)) (lf 208914994790460) (lf 6443139139))) (node (node (node (lf 2483101701) (lf 783709903146827800) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 1044920335634071572) (lf 3154485291) (lf 3154485291)) (lf 5973385241) (lf 3260743)) (node (node (lf 81000834017446539126980612) (lf 774706002426953758) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 140754334040102) (lf 134702322458773) (lf 134702322458773)) (lf 1925283) (lf 94568939094032)) (node (node (lf 10671562903) (lf 963864884029259820) (lf 10671562903) (lf 10671562903)) (node (lf 4362575917) (lf 90169080578056) (lf 4362575917) (lf 4362575917)) (lf 16040960233) (lf 810742495423397932)) (node (node (lf 1466531) (lf 1130512367248523272) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 134151559610406) (lf 48933166964745) (lf 48933166964745)) (lf 3350935) (lf 85768349646864))) (node (node (node (lf 13221798021) (lf 963853889584152600) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1130537656955863062) (lf 1433647) (lf 1433647)) (lf 2056413) (lf 3318163)) (node (node (lf 10671480971) (lf 864777995511398430) (lf 10671480971) (lf 10671480971)) (node (lf 855785096216887446) (lf 972885282054144068) (lf 855785096216887446) (lf 855785096216887446)) (lf 15638241445) (lf 107212584845336)) (node (node (lf 31337759301641) (lf 95663954690094) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 1153029265873731592) (lf 4362592303) (lf 4362592303)) (lf 9224480056519836713138) (lf 95668451147822)) (node (node (lf 8412490009117514285188) (lf 16845471756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1958087) (lf 17181474884) (lf 1958087) (lf 1958087)) (lf 3277077) (lf 92365419511824))) (node (node (node (lf 10134610055) (lf 774704904257503260) (lf 10134610055) (lf 10134610055)) (node (lf 3154485289) (lf 15973179502) (lf 3154485289) (lf 3154485289)) (lf 6510321693) (lf 3342697)) (node (node (lf 1220629) (lf 783718698971414568) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 1062958374113345606) (lf 12416622761) (lf 12416622761)) (lf 16577798375) (lf 89620667236380)) (node (node (lf 972861642219094152) (lf 105558754000960) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151800) (lf 91268994875406) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 135805928259798) (lf 963877535526600768)) (node (node (lf 1384489) (lf 1107970729880502284) (lf 1384489) (lf 1384489)) (node (lf 102762974726246480931749908) (lf 134156257230956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227941) (lf 98961684070416)))) (node (node (node (node (lf 1138823) (lf 7084261376612771282968) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 1130537656418992142) (lf 101716168335497) (lf 101716168335497)) (node (lf 53332287348821) (lf 7969885260326791331908) (lf 53332287348821) (lf 53332287348821)) (lf 3375425)) (node (node (lf 92369178402948) (lf 85768350105628) (lf 92369178402948) (lf 92369178402948)) (node (lf 31339638579237) (lf 1130511269750145062) (lf 31339638579237) (lf 31339638579237)) (lf 193520556818524) (lf 3416479)) (node (node (lf 810733705035423890) (lf 810742496027377708) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564843) (lf 1071986464089030764) (lf 1564843) (lf 1564843)) (lf 7315742765) (lf 774711505823563816)) (node (node (lf 855771350710796430) (lf 1130485978969063432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125357547602052) (lf 91270471270436) (lf 125357547602052) (lf 125357547602052)) (lf 7986864191) (lf 810731499300257808))) (node (node (node (lf 2483200005) (lf 7084360455804573614104) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 1130534358286712852) (lf 11745452171) (lf 11745452171)) (lf 5973286937) (lf 3457353)) (node (node (lf 85771370446980) (lf 6641611579735509680158) (lf 85771370446980) (lf 85771370446980)) (node (lf 9002839869819446395028) (lf 1130512370469748792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7315726437) (lf 107214463729680)) (node (node (lf 14429659287) (lf 810743595539005486) (lf 14429659287) (lf 14429659287)) (node (lf 4094074909) (lf 108860778528776) (lf 4094074909) (lf 4094074909)) (lf 1958121) (lf 94568939356204)) (node (node (lf 88255274414894044227608610) (lf 1062934733338279944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259970569) (lf 108863999754296) (lf 57729259970569) (lf 57729259970569)) (lf 3547567) (lf 810734797835190288))) (node (node (node (lf 2617319431) (lf 711654508132024348) (lf 2617319431) (lf 2617319431)) (node (lf 3154436111) (lf 16845684774) (lf 3154436111) (lf 3154436111)) (lf 2056415) (lf 3473761)) (node (node (lf 11745222791) (lf 86867056361502) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974287171734) (lf 1062957274601717828) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 16443547813) (lf 83569326710808)) (node (node (lf 48932092846089) (lf 864790089602433076) (lf 48932092846089) (lf 48932092846089)) (node (lf 516143) (lf 8560262102494514708488) (lf 516143) (lf 516143)) (lf 7852433461) (lf 98966985867316)) (node (node (lf 10846892702916925472774) (lf 1130504670935449612) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1071978770662473870) (lf 135253218738246) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3424537) (lf 94563100622864))) (node (node (node (lf 13356032135) (lf 783712103512260636) (lf 13356032135) (lf 13356032135)) (node (lf 3154452497) (lf 16510050422) (lf 3154452497) (lf 3154452497)) (lf 761933) (lf 3309933)) (node (node (lf 46731190542357) (lf 7896017203845363302440) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 1130537660177088582) (lf 12416524441) (lf 12416524441)) (lf 16040911047) (lf 89620667334684)) (node (node (lf 1286299) (lf 963875879145537600) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 134149948997646) (lf 565315) (lf 565315)) (lf 7986815065) (lf 13086851144)) (node (node (lf 2751782921) (lf 10403037198) (lf 2751782921) (lf 2751782921)) (node (lf 48934106488855) (lf 17181818990) (lf 48934106488855) (lf 48934106488855)) (lf 3162407) (lf 105558753935376)))) (node (node (node (node (lf 1335435) (lf 711652310450946072) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 747682760227078164) (lf 128105521160357) (lf 128105521160357)) (node (lf 53332287348761) (lf 1153040265016705092) (lf 53332287348761) (lf 53332287348761)) (lf 3547567)) (node (node (lf 11476787339) (lf 6641584558137745408030) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 1044926383417786406) (lf 64325255864357) (lf 64325255864357)) (lf 1892581) (lf 3539325)) (node (node (lf 17044108140563) (lf 864785691555921964) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466523) (lf 1130538762373087342) (lf 1466523) (lf 1466523)) (lf 15906676909) (lf 878300894658461736)) (node (node (lf 8191210140077751713934) (lf 1130493675550572552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504384708614) (lf 129753378816036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1720439936224313406) (lf 963853888912556048))) (node (node (node (lf 10000343173) (lf 864774696439644184) (lf 10000343173) (lf 10000343173)) (node (lf 7315234829) (lf 738675561106538518) (lf 7315234829) (lf 7315234829)) (lf 1777816) (lf 3424597)) (node (node (lf 94568470126724) (lf 7895990176750040891422) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416606359) (lf 1130533261190987832) (lf 12416606359) (lf 12416606359)) (lf 7852630117) (lf 117653515821072)) (node (node (lf 10671546503) (lf 864786790799114286) (lf 10671546503) (lf 10671546503)) (node (lf 499741) (lf 135249057988616) (lf 499741) (lf 499741)) (lf 2105581) (lf 107213927219244)) (node (node (lf 99517413531813) (lf 1130537656016338952) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098123517960) (lf 134152767569976) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 3293449) (lf 963857187447488528))) (node (node (node (lf 4764852231) (lf 756690504137375772) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 13288824902) (lf 96218744414351) (lf 96218744414351)) (lf 1728667) (lf 3162467)) (node (node (lf 1140973581) (lf 7084324435803647606824) (lf 1140973581) (lf 1140973581)) (node (lf 35737953542169) (lf 1130537660042870852) (lf 35737953542169) (lf 35737953542169)) (lf 7047274567) (lf 878288799225069596)) (node (node (lf 101715094462601) (lf 98961684234292) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 91268860657676) (lf 12953575583) (lf 12953575583)) (lf 16443654324) (lf 98966986031156)) (node (node (lf 10847144907794593103878) (lf 972862741059141644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327403610181) (lf 134154915053656) (lf 64327403610181) (lf 64327403610181)) (lf 3490077) (lf 810743593928343568))) (node (node (node (lf 79790579942186610048679940) (lf 7896017197248293535772) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362444817) (lf 2097403) (lf 4362444817) (lf 4362444817)) (lf 6510338135) (lf 3244399)) (node (node (lf 46732801187861) (lf 92364614467624) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288604825) (lf 1130531064315183192) (lf 106115288604825) (lf 106115288604825)) (lf 15503777959) (lf 963856087936163868)) (node (node (lf 1286173) (lf 963875879816708160) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 107762072190996) (lf 1614019) (lf 1614019)) (lf 7852597305) (lf 13087014984)) (node (node (lf 3825541157) (lf 1130494775464869902) (lf 3825541157) (lf 3825541157)) (node (lf 119311441748167) (lf 6789149506826970382372) (lf 119311441748167) (lf 119311441748167)) (lf 3326247) (lf 6443040784)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084324427007554584600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 1130511268542185492) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510288981) (lf 1153051261475323992) (lf 6510288981) (lf 6510288981)) (lf 3260741)) (node (node (lf 42333143965709) (lf 6420241643651337650206) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593222676) (lf 1071947981182058534) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1990887) (lf 3506559)) (node (node (lf 87421443301523) (lf 94563100852268) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056347) (lf 140754334695542) (lf 2056347) (lf 2056347)) (lf 1648378493627318318) (lf 107213658783784)) (node (node (lf 417827) (lf 1130504670667014152) (lf 417827) (lf 417827)) (node (lf 48933166964805) (lf 101166210285606) (lf 48933166964805) (lf 48933166964805)) (lf 3195139) (lf 864776894657298448))) (node (node (node (lf 11074117765) (lf 83568521478168) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674276) (lf 891797948437413910) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 778315) (lf 3359067)) (node (node (lf 25840603766799) (lf 810734799445983262) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416508055) (lf 1130538758749208632) (lf 12416508055) (lf 12416508055)) (lf 7852564517) (lf 734172511369134104)) (node (node (lf 7895918115861830975622) (lf 864786792409727022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 9002758780282980319240) (lf 12685058221) (lf 12685058221)) (lf 7986913395) (lf 95662612267043)) (node (node (lf 125906229502117) (lf 698139315498287116) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 118760409858116) (lf 59928551661581) (lf 59928551661581)) (lf 3211535) (lf 864783491727163408))) (node (node (node (lf 9597689991) (lf 7084324429206577840156) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 15570526312) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1810525) (lf 3342691)) (node (node (lf 1543675923) (lf 7895981175048344272936) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 140754334285892) (lf 4362543145) (lf 4362543145)) (lf 7449927719) (lf 783715955829489692)) (node (node (lf 119307280490633) (lf 963869282075836468) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 134149814779916) (lf 1581121) (lf 1581121)) (lf 2023543) (lf 105564055633984)) (node (node (lf 15503532199) (lf 1130533258238197772) (lf 15503532199) (lf 15503532199)) (node (lf 102762974726248130400632900) (lf 130857453863016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3490079) (lf 963865983540641808))) (node (node (node (lf 79791760605869320014209028) (lf 864776895999770652) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1466419) (lf 891802896575283236) (lf 1466419) (lf 1466419)) (lf 6376054815) (lf 3482023)) (node (node (lf 99516071190675) (lf 92365419806760) (lf 99516071190675) (lf 99516071190675)) (node (lf 516123) (lf 1130538760896692312) (lf 516123) (lf 516123)) (lf 13282128667113555558440) (lf 107212853477404)) (node (node (lf 103914386137229) (lf 6443139148) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 134150351650836) (lf 46734412161093) (lf 46734412161093)) (lf 1693417238545760312) (lf 10939531340)) (node (node (lf 57727112224777) (lf 891797947900542990) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804250415255) (lf 1153012775078117412) (lf 135804250415255) (lf 135804250415255)) (lf 3309873) (lf 117653516222480))))))
set_option maxRecDepth 524288 in
private def p19823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181e31f84408c03190422043018c120c022cdc60706010a0630082808007166c00145a38b46000a2d2c5a500050ace0b182b2999301746714cb583423322653c1a3194d06c625d81b083fb017465a40b783fa02da2d0c3770b41314e1aa8c5298cf01b463340e582e603922a3c5810a8d07960d181e4830305bc0c0418782de061a0e5c1a1039507260d081c8838b06840e241c78342071a1c4c37707110e761bc839c838706840e1419182e206420cbc171032d063e0b8818e986f0cdc61b440189e6100263dc37718f50c1e18a830f0591091608f801e84830904183824499ab00c466a4ca183e23282167c37907f60b3a687c4c9071531061ac8c408bef18342fb4d0d840613fa685c2b5064132860cd825119411a3626b868c991f11e46474d0988a6102a683c64b0c6b1a3c31a4cd586de12cc66a4cff86e233fa1c1c36f070507560cd81d49a0b066c26c81d49a07035403c4d0189ae0e4a67fc3ef072933660cd8cd88c770fd4220863b0d0a190a67ec4d919bd33ee25984d509fd0a962a184cd054916762dc859d09fd33862ce85b88d0305746704675995201da200c37900da10041ce46598a3e125433a86890cb119ae344866a8cef1a0433b4cf9846e12e41df8cf299ef17bc13e4cf582be338601b808a8cfb147c2fb860d0cf90e36262838c8c0b1a6c3028300886b050421a4cdf833607bc670461b82be00dc04345f980ba338c66f85f680ff186c344805d00fd17be2fc85ee99d313ac1098ce88b931a1c2e4438b86ee01041c54cf38a0a144a678c0df02390ade15b832099df0dc46698ce319b7336c3144c8786f2139c6434ced89ba147a675c051072533a62628502854b0a942ac407f8c4a32d203ec07d000201fa673c2510a3d0e361bb838c99cb00a466b438d808a0e32671c19b09c60752655c19b028e32ac03e4ce1849e074a66fc60d0c5632d266ecc6d0c491a3634685f699b7191c2fa4cd984a2074a66bc36f097a0f5c1c1468d8c1a18ac1c9440986f21a32203c4070896102266ac3d90705189e2668c988b9b17343134cd389c20fcc1ca4cd18cca01ec2dbc6470b6d333e0ac806101150b3e279806507390b36166830d059d333601a8cc09997130c28140b7833202da33cc19b0cf12ec62f985c18d02170233cc4d900b207522e6c6790b990ace10d808c855f0acc18282ae96eb332c5ba814b1761332e0a4814f16f115765f98b9d05362e0a2abc1a1007e070a24cc55d0932155a664c4d103950af6063801e85730af415c8320998f0d64163466781c604fa2cec60d0ccd08e62ce8660836306640158239036133160718110998702540694cc1812a02c265fc5430ab1182e18086170c1506561ae8194858b159c1628402997b0b0c201418582de061265dc095015d32e60ba816f015d08ae0d2822b003d327e0288c9e996f309417b810a8c470d541b2459d8b3a188c1c94cb589c60e4e1b88392870f0ddc1c34cb386e201741ca4cb185060c82657c309063608f2656c1a309e212b2655c1d5195330c42d84ca7841e13c403181e4994b15342a587e6994701e42f2c5e50d1216ca2fec6810bf9328627f81d3186219822fcc6870bf1327e1b8839300f2188c34385b0993b15a45364c9b87be1a4431bc6850c6d32661bb868d80760e322a2c4ad0b02151422e45a98d1a16a4325848c8d071a442be85ab8b561a0a1c0c36f0701325e2f18b958d0e188a5c7cb8f174607a45ca4b8f83f607c45c74c95833206c2649c061010d02de14a84b5005e06ca04bc229012e034a059c0b3000e02da61ac35b186932462b18590883b0cd4288858a86db19443298612832705c40c9411388c21074244410f821e0024089436b834200e426782a3042a0722047c36d06060daa046c08f000a02322d0c0450711167e00185a10b3d323e2478c8d8b2a322e34c86488b9f1a142e74c89896a06c2633c37918cd321e1fd839c990b0a2c1904c8385060b221c7c377071d32061bb81a1008e007a2e2c6890b8919ce343867298ff2834505845c98fb31e43314c7b89a2011c1c546218c8e188263cc6890bc9319e1fe839c8bdb038c02182a70221169e2d385ec813305d404c45db98ce176a63bc3c9078e09822d7c5e1091e16bc32a4c7198e2176a63ac51b04c131ce068826098e31a6c3244c6f8452098230fcc69091d0656243817101a2065230ec61d0b7b1a042de40fb81f6187c2e3c6790b8d19b6340866c98db1a2430d4c6b8ba6192a634cc2d0c95319e34d868a8c7b194c31e4c658c42191c2f54c638676313249bc34b069e24da630c54d0662162262fc22904b931762d6869498b7026c2868c4c98b31a643454c578d3a31566168c4898a70cec1b24c49865e3122628c2f31845313e0d281a7064131361148242989715ac2b48bd2989311cc2a68588988f30ec1b045d38d1e174a622c1b7067e08f2621c41107a20f8a620c283187f08a419f8320987b05ac2398178987730b43084c39868204140c14c3788e6162261ac171024e064a619c5e318631a1c2f746158b5e185232bc59d0cae1252617c171032930b6347868c9857183c614c69b0bb5309e34f85df8ca6177a34cc69b0d3130961788c2386720d922ebc33f047d16b62d685d6830705bc0c1449382d6119c1948178892305b423d8349031510e624984390921142e285831b08b9) (ReplayFast.packedGroup 6 0x36c1d18c9e9bd3079c54d837915ce01742718377159e0e846f48629072537a602e84e302ea05c42fa8c9103a6282412380d295bb05cc0ba81a3003e0ddc1bc849b15ba27745678ae7005a37a454281c703ce082c10689af1602036c1d784d7193d37a60b782331bd12b761bb83791bce08d425d873115ba27444ea80330a5e276426b83a11bd707ec694cd290c892b761df83770a622b726f3c49b06f20ddc0b78de7046e37a639886dd0d53027c3544de782e605bc4e889d5139212e40e381e70412082c10689cd130a276401483af00a2135c27f86650b6e01ec0a08149021a26fa395c3090636090c4ee817302ea27846f281a30e56007c0f381fb0936071c4e44de593c2277425783090636090c0b9831102ea272c12e82510e4608d44e481a11902007c4e8837913aa01741d0865e8e4705cc0ba87230e42007a395c4d5095e05cc0ba81a3003e0ddc1bc89d113aa0e8427f8661172a33ac3958de3846a2722675c1a302e605d467581e7040a261401c801f0936071a675c17502e632044e884d50346378400f8379093627540e383a1041633ac4c24de182ea05cc64089d1004200e40218985137e0ebc65084ff07ba19944f185b7099e37840a489cd041207126f0c07b0c6601444de8ddf87922752395c37913aa0e8439541c5854607126eec0a302f5376e0ec82ef044537662338d78827304cc09c801e9baf11e40b584670c01375621b840682770d6c242813b0325064624281290321374e2428129032537462338dc49b9f119c6e28c6b091937362338dc51b9731ac2474dc9831a31c6638848c9b8f1a6461483511b66063428d80b9079d34262418d09079d3716199809d02f5370e0ec825e84c70414157425f84c60c3c12f4daf868236ba20ec4630b5210726e0c1d9059936fe2af82c89b7b0764183c30704b936ee30a84409b7311946304db787a603926dacda10d2136ce1a884810b2936c61dc80989b5f04140c04d8781ce361a6d6c35518a131d605c8c749b57076412e4da988c2107c244457d884e15f26d3c41f07c53696288846f0b19368e237841c9b4318dc1f14d9f83c2331a28ac5170a2a12b26c7c47d1b1d36762b18d9b8696164a68cc3531a31366634b8d709b2f06dc1544d958abe365214ec3310539365609784049b27149412e4d918bb218e26c7c5630b25221620f88849b1b1a2c630429d853a180c34885889b1704141564d89836e0aaa6c3c54905593616034801e9b07152c2a689569ad708546b54d8188d631826bfc54b0b0935f620a84389af70d442c98c27031935e607681789aef30b46304d75862a08fa6b9c46b0a9616226b8c54b186d316662c85889adf18dc1ef4d6d85ee023a6b5c039011518f631e869e8aff1a442d5857e9ad31a4c31883c29acf0d4c1728c229acb010c0e14d63822a35862af82ca9abf076412d4d5d898234da319c04b01b201da1f3c6070c660f9a651c02701b6328c6a84d5b81b601f267ec3dd19f93566268838a8d0f01a43434d57807e071a6aac2950359354e2428c2e9aa312d469b4d4f89ae0ea401384b507f13536014807a9a9712d426a8d291a6d340e011804b1a0511761fe867e87f3167403c43c5878a0fe41fb845c871301041c44d49898a0e2a691c20d1a45336626f8cd89a8f0a840e4465389be194a6a2c29511d9350e14182ca9a8332a40e94d3f898e140a69ec4eb0a0534ee27b81e499270564649468f80aa1a3a69cc3eb086134de015823319291a3e04980d70d1d34d626781c89a670a0c1ac82ca9a63110c2024d2f867e3132696c12301c934ae0308157011534a663c866309fd102626284089a4f0f641c14d259a1a178a632c1fb0756130464a8c650705348e27584c71a4307940e48c41038d347e26881c89a3b121c0c94d1b89b207d40e9468989c6017412886888d0f09643434cff80b633fa68cc2ed06c9345e1a983669a2b1234300864a8c3b0a0c15440a78972024c0168237014e18741c04d1389920e3a688c42d082a1e5a686cb9503f933f625e838299df12cc32f4ce3849e074a347c24f0d1d337e19e818298030a140724bf780c602220f6c1ed180207c45fb4cdd99ba0e522cfc0930b3d336e01d8cd5898a0e3a540ca7f15021172669c31505a132ae24381909943322425980310cc631b41c14c9180aa093c26c81d2991312cc27f4bf999b633225d8c0570d351a2634481fc8d3707f4271824f0d111a3e0618bb103a51a2631585f703a507b610181ed17f11a1e27881e48d0b04fc1ad8487185d19fe27b839c858b13d416241f383e632aa32fc4d9194119762578d0c8a17160c285465b809633f2329c04f19bd194602e8cee8c8f0dc4669464583323222321c47d192105e60b58178831b05b40c641af833206ba0dac199036906b60cc81ac836706640d9417b82d605ea0bec16b02f90e161b78384831705b40c541d78336075a0e7c19b039d0e561b8839483a7066c0e941d1833607421cbc371072d185e1d58cd48bc3185c2f045d98c2e1762306c6530ca1169630685a48b7318342dc45a38c8e168a314c6470c5118c633f86308c5f19fc31745c38cfe170a316c6850c59180e34286028c031a3c300459b8d1e166a303c69b0c0d0a0634482808b771a242dd40038d0e000a24ac65f0929190632e84948c7f196c24a44418c8a1102304c6430881)) (q (ReplayFast.packedGroup 6 0x28ec563840507e22194493809f0fa506d618d831103a61a6c01c8a850892116c01b85050bfe097412380210612090c2288457036a272467c86690ce6147c26e8c77150106d60f38309062e07ec0fb81b5077e27644df84eb1996278c15883dd053624420dac4b90a0a05bc43085130cd219bc33886730c42169c28f8385036a136c07b8a1b058228ca2ffc1d30d3600842ff866d0cf608d425d8c950bc619cc35489b300762b4a354c24706360c44282851f09ba19f401d8c77158519f618d831118ee2692336c3090636090c123831104c219b433e85050d52261467c866918ee19cc67689a48d5300e4524467d936600e4543466d897200840b78235192a178c2f385eb0ce619b4310867d13c226cc1df803710c2236c35483848cfb141428f8cf909ba377a2fdcc790bf519ee33d80470076265233dc9a1007229f22ffc31b0622074c12e8261048e1a6c01085ff150a19f425d8c950bc6179c33985fd04fa0c6c188824701b6278463b85050a3e13744ea45ff86360c440e9825d04c2091c34d8309048605cc0ba8c810bfe036c4f0898b18ee14144ea84dd00a2147c1c986290cf517fe021817502e6320412380210e7a1d0c46c898b046e09f42fd85ff0cd616dc67c8077143a050c0a489af94760afc554498b93a20e8c6ef48d982ea05cc64080790b6616c42da8c6d172a17f413e823713a226fc25c8cfd13c633ac4ec820d09d6332a3a1c9e115a608dc1df81d911b51cf60ba8173190201446ef873d07922baa39ec23704fa17ec3358cf90e4f0f24561467d8042116c228844908ae2a144e48a8701b609f42fd85ff0cd616dc67c8a7d008a285428e867d00ed14760a4814314f60afc51b41d383a61474524467d80a20f24540451d8cfa074c28e81e7133207e40fd81e509d626aa28ec51d03a6299c54281b10bce17f4395817502e2034c4f7472388f6372228ec67d06120c6c121869b03a6299c542844908a2116c22b850b004227244c284bb03f232542f18c310e4614744e5804f19b1147628289c9097600840fc8c9518f2198c2f585b70bc617240cc800b001a1cf44ec84eb0422273428e89d106de1c9c32b853d0a0212b2393c4db09ba279c4ea8c870792275c4de814f0c6514764e689c90332002c0068309062e011426289bf055212b414a853d0e4e240c28e86568e7b135427f83af07520ec44e889d513ae011422e867f137e270c1f5804d0e5f050c678472386120c6c121817502e2378c46a467d938a1a6c01d83090636090c0e98a67150a05d40b8867d0e4606c42f3866d0bfa33e439580d313f51cae12980d704f91c8e01d817502e229f41df890704a6034c4f9467d807619f453e83bf0e4519f60f3803b03f607a439183bf159619f454647238e46241a354c083145a03bc41041d383a6299a33ec4eb03c9074e0ba817319021a6c01c83090636090c28281d30d5227444c284b90cfa272c0f284d309d627641028de08cfb07bc33e46a9846e1aa41df890711b61c8e13787ce8d5308dc4d086a9151a079427b84eb15862b2c1d4820511b11aa612881ef11a9074e021803902ea05cc640802103ce06e435482370e46268450e80db0e562a3412884df009e09f42f781d28e57079c0ba8173190208241068aa91596052426a872b0cba33846ad472b86220c5c1d483b115862b1c33f84f718ce0fec1654723846e05bc1df84b919f2241c430890f0cde09443108381070a03dc50b898b041a0ebc51346a983ce141401c817502e632044e88985097219f44e5820d13b213546f0467d84a2137c027867d03a51a6e184831b048605cc18881750d361aa40d081a9190237b400f83790e461cac11b8de713c227444ea89cb1bca097412889d9043226141d1873c8e570de418d816f062227745878acf15ce1cac12e8a9b04a21d0c05186e08e57137401681e7041608344d78b0101b60e8c028807919c23222391ca6306120c6c121817502e61aa40d0801f03521a6c1888de704ba1c8a354c69b06120c6c1218173062205d4542872f1bd209740d1801f0d5237bc39589d90a7227a26f7c377077e294a354ca8502de1b7435489dc9bd32a14391c7231bd2116c0b9845102ea2b740d1801f06f20f3a6f4c17502e2034a6f1c25301a626f2542ca851bc62772542c233046e2a1256ecadd04a6093c54f4add88b61144224845713ea28261288c7e8d370c2418d824302e60c440ba8add14120f2c12d8de91bde06846408ded003e0de46f889cb137a27444ea80550d360e841d189d9043226126f8c2371be61c8a6f7c31106120c6c1218add0796096c504817302ea37c411b8def0e46007c1bb8df38e5e0efc546824f13f537c64e589bd1392093c11a87229bdf0c2418d8243141205bc11b86db0e5e027c3534de995ba079c6f6852f1bd137b60b98175038e068424d801e8e630d241b0472f82e605d43978731003d26666f681e903f226626f6ca7903de26526f4cde903f607c453c4de9950607a454b4a0986120c6c1218add02e605d46f4801f14122b3c24e838e94132a6c0d08a8503d227746ae85e3186228241e38ae69413138c02e8a089bd30c2418d824315ba2a6c4ee837706f22b3c573802d09c601746f48a85046613040f48c950bc630c4504cce3079628226f4ca9b06f22b9c2718377159e00b424d81c703ce37a45808219135e) (q (ReplayFast.packedGroup 6 0x26ba152c0f30365096653e8a1d099626ac11d81cb0542088a05ac1f314c60a9412c80210052009c0b78175016a08ec6898a7c84b332e41c3803f000a0c5c118825918f21914524425984b218946808a5684b305d40b88051009e012c54889ff04b2034a1c3c16f01650a960f9831702de0a9402884d7070e32e40598021007e08c45438645192e0e4a1c3c4d7062e05bc1c38cb901660084020803f046229f425a8d28870f135c0288317047233ea152c31702de2bac65c89a50166008401f8ac3046229fc67d8c7d0c8907ce18b8a63008a1cb400280490a1214ac03485a7070e07cc4e5802300f216dc3328d130cd107ce18b80450a5601a42d38a630a120e1c2ff806700921cb426c86510c42008c01289d51386151c4f089bf07f207cc25889cd054a278a328c04500921cb418b80790b6230c468d8251062e13643968c9f15d517fe02280490e5a276454b8b05004619ba2d3c3cb0a55151e4ec89c31396279c1d48650870f0114002854715c60ebc1c3454787520e8c6898aca8a5714242ff852b14c51426038804500de1424110831100d60c6c12d8049000a0c5c53183c71a26151c54b8a791396169c5464547808a01242a38b05150e278456985a7875e328a2a3c5a7195e0114024872d19b217d42db80790e7a095446a867d075e1aa2284c04500d601bc03680490e5a01c42848223078e31ec18b86570a8e282c50289f519de27ea2a3c5470b6216dc61886650cd2196c3298b048cd32a5c54f8cfb1519195e18b8c7b0c421cf432b83af11b62a3451d86690cb628742fa85b701d1195e3108a41152e1a6c56583ad0cad1cf650283af13f5195e4c28af50b6219a40748a268a8f340c4e24509808a01ac03783170a120f1c56e450986220114035831b00de096c39687bc862f298c0f385350e861cf44de89ab008a01bc0f385350e8626f44d580450e7a01a43a1845b08a20f3c284853503ce0c5c22b873d0cae08140fc8a83099626ac0228015000a32b40e482a30582151a32bc2050cad26ae01f89aa8e871d0c4c849bd949207fc52f49ab899608ec0e347438e86079c4d580888e87017c03180650e86114422d8527079d26ce00289ab806a01124d2c0411971268618d830902de05d405780b3007e08fa4cec3a30725265601a8088931705cc0ba81a300de007a4c2cc31039d249e240818c924b11cc19b858a923f30ac1b048db875e0ec456348d980de34ea3a1ca5f03e2293239ec1ef040a2a5a2fdc3f304fb17ec13e472f84a233dc66c472d808a271406b80db13de017c4c84045808a14dc53a47278992326214dc29b14a51aa64ec8233150519f633e89d08d3728141278a968cfb08cc53e467b86360c440ba817101a60f3412e41b5836a355233ac4811af519c6511814f143519be03c8ca919b119b6027867519b119a60b9816f00860a840b0810a8caf08045594621804600a44e845ff88b611441e745bd986633622d3c02700462722159c3c70b4e0ebc1d482b28b4f26941d089a0870f2b0c26483868b3b28b43978a448a7b012c0268a0118ce27b2285c13f147513160288d4e87f3017432f43f383f63542159c3c715850ac60288394827f05cc0b883fd027d074e2628d3c836b179403b4045808a298a074c04d028601da022c3090636090c34d81b5008a2644074803b14a600dc11b83bf03a60efc1e3891f14420e842978a2683a70f1c48f81d30537295c1d08a5e83a700e401b829b09ca074c665429b82de2184184831705620a6c48741d382de218401b803906120c5c041821b10420aa4076890e81d300844c2803b0072274454289c901d214bc4ec40e9897207ec3228c790cc60f1c4ea83a109ae13fa022c9c5036a1a6c01083090636090c06d81d30566011405383cb1409029e02884af040a0ea426b83f8808b01441b880db046e008404983f3014e2b2c02380451506289c0cc81f90362178c2f385eb000616f42db80a501d201da053c0db0746029a1f9c4af040a0ea426b859d1a050ace01083c701b608dc5718205056616cc2f883f3008a28841e589ff192218cc5488143029228fc15f8aac87e72b0c1df87ce856712bc22d817308a2112422b817518da31e40d88a8119022b0c1df83af07010a6e07b892483a714bc0da40a7877e029a0dac69b00160034184831b0486116c228831108920c5c22b850b03a609742ff81e7036a07e4102820107e60a6c5438b0505662ae21f9c31708ae27244ec89cd0567131c27582c107e50a6e224845b0d36114422b850b06360c440e9825d0bfe079c0da81f9040a080414d82610042002c00683090486036c159853d077e1c9a29ec2370f9d0ace1598acb097233e41df83a30a2719bc3108380856713741b882370a0a13ac1598a7b1552131c25c8cf9077e12b4334872d0a7a195a159c4eb062e115c15f82c10566131c1f9c4ad038a151a159c4510722115c2058a7d146e2a241df83f3124d0a6e005800d062e115c0238a83056629ea0dac5ff03ce0c6c18881d304ba1124228845b08ae142c34d800b001a0c5c0da829b06fa19ec0fd81f713562674159c4eb098a0b042568ccb0a8d0a6e0da898503a6299c2828247134233e4334867319da19f20dac69b00722a1401d83090636090c18881d304ba17fc533816f08a2115c0da867b13a207ec0fb8acb15520b0415f82b315b2) (ReplayFast.packedGroup 6 0x3104396c0210e5a268628689a08b0f0cfc1908587020e08aa4e1c22904b6317c05c851b1386249a513c1e304b9288e1ab836494430d542928c6e941702a400f438786be0e1a4e1cc271b650e1e1c389c302de285462049e38452278a291c5170a45278e1ae8a0a937f02ac11e497f9ac605421c3c34b06560e1c4bf86970c2a09c44df836092ff236c195897e82a701d4217815292ff0b9c141867b0a921624237846b12fd270e13c83871442288c42d832b0696278c30889c306c1288e1ac8229067e06dc17381d9047e317c293821e94430a0c138833f11b621bc0db82e706560aac154854901ce278461e4a1d8276211a50dc28501c60aa250bc32b0b1128562cc8a76942322b44b3890a9417149463945978abe146c2cb4a05836e0902500c1b905510e1e174838693ff017c03381668cff1e74350451d861a0c5428e43878cfe0e1c1a5828306b209dc4ce81d90a7a0b2422881150abe22b424089fb8b4e309c0c549f58b4e358c0c549f3834e26ba33fc33f070e09e44f9816f020a0a0c1ac8c410cfe0aa42c08583099e06840db871f095a14840f18c5e93e70d2c19f832b050627cc0db81d90a7a0aa40aa821c93e70d64114885b13c61a742ee8197113a27b66d98c75124d27ae62e82b293c730b42e984730566162c04d850d1a5d277634a85ad05350e1e4c88283067e0e1c08282a9036e236a1c3c283065609c4437847311b60e1c33d80e70a92278a116c583045a0c824b3c48112cd09160928244870f0e1c34a85ad13b927a602f8088870f0cfc0db83868b0f0cfc19082a9037a08aa15ec90b0e8621ba066c0cd05790c5e0db850d0a920c5a1c3c2a9055e0e1c2a4850d0b0d09fe13f8604831b0d340c6417382e60a1461f49e788e60cdc4f1c9e102f126f606589bc93c3317461b49dd90de0a6c4a349d9837a32ea4ebc553055527562ce85dc93a3154c15649cd8202042400f49cb8aa60aba0cbc127032d2726267855293870b7c170881a827304e40c949bf85c220b24dec0c5003d26ce2a58bf28e6f1cd439b84ac935f0a1400f49a58e86176434b8d7112e915f62a5857c933b09e413b88e08163060c0588184932309c413b890a816300f4058498b812e330c6224985850e0c824b3c0bf0319236e13c827111d51f6e53a8c408f3b18541b0474388e63712291c33f037e08a411f45218a42148c25641f3874207ca39ec4611b4d1aa60198c648d3701444ce40e9804a03a233fc3411b1519f61978d788cf70cfc6c44671805e3552337c1fb1a9513160ff84c48cdb00c4693466980aa338a140c19f050111c619984708b4f12042d342b3866e0aca32dc0651329071626781c48caf0eb46724653806233f222ec3351b4901b6036845c8ca307c4648464780b6191a0cbc487032d08ee265823a8c8b01bc33f4621808e32d22ffc35118521a642ff461786ae374a2ffc4810b4e062c2af8115080911c62388ddc8b93119c197842d091a31ac6ec45b184a636ca2d3c3510b25167619b84730ba630b40bc8d87186d151e23580ef066e05e229ec1d9198d0a6e238829a832f0d7406881968a5711e4246451d850a0df2285c47708ce1232284c47f0232062a260c48d08b7322c2c9445786b2357a228c12706b60b1a1c3c315060a06dc11f437d84ba098404a8d84862f0cfc6ba82aa86230cac6b942b388e605ea158c5af03190a6e04f817a84b3107c4b3423b807e08ec0e541f3805212cc26b81f300f616cc2d88c6d172a0e0c20882b083e7135c01484b3084e106c66e83828367013c68d40b582e605d405a414b89660eac32f413f85ee0872010c14b004201944d98cb9008901f6043808902c6087a010c021132226cc03e8a6306360c443938cb9027e0114031805f04b606cc02f89ee8367018c14d8a4d049e1f6a0a5c0211321050e01984c1192904fe65c872c8043008403ec53514c50086038831714c60c6c0b7831103e601f46878a5f07520ebc46d8ac319720014010803d007e0acc50e8a7d15a60f2413084b513f6012c06c82530f3a04fc03b866d0b6616c45468c790b9213dc33f81b318ce0fac075811d147504fe0a081430a1502d60d0803f003d01f652f81f300e2298c05a837900fa00840148027004a262c687825880fb02d41e381f3016a01f41bc8317027e262c020803d007e0e1c06c83c913f504fe0f980b500fa04fc18b8a631a1e2a3433d804f13f6036403c8add029501f60f9807d027f001465c407d816a0f1c03e84b306fa02d418b867b15ba04fc025814b0893036403c414b8b6216dc61886651a3619a209fc9f50892013c32f407d816a0de40f9898b007a01f406c813f079227aa09fc3c706f2262c01f84f709660c5c06c844908a213543318665194231e42db83d90a1201ec1e4853c80fb07cc05a8379131600fc01e84b3062e04fc03e8cfb078e28b203ec317016a0de44c581f3007a00fc259813f00fa16cc2d88c6d0b92185c1e38379131600fc01e807106360c440a5826111b2089415f84f70a7a01bc67d859d07d619fa0a5c0b908a101f61bc898b007a00fc259813f09ee01e403e804b029614f41e6845199f6112622d84510892115c1e48c7e827f0014331866518da31e42db838300f201f402681410a12284415f813f0ce11426152851c870f29f450e84b515a6135427f86630cca31e42db80b701d2)))) (q (q (ReplayFast.packedGroup 6 0x2c163d58273113122162148884843b068c10e461f88f6187a580c0d901ae2c8250dc42d14352bd60328aeb80720222565c47b18e2062a50dc4151435041e01c89e8819b041c07f80cc935f13342a948e584ee224a46bc465142d1eee135893c885710ac3dd47f5868205bc62789af06411f66306848e8f7f107c21487f48f771eec56587bf11ad1eee48288e504ea1f62215c42b0f75127e24f84970aa52b8e0d081a715c52b9e216841f10252b8e255849d13ad2b76188832b188d0ac623d83490561226644c88a304ea1ec256cc26b1145096621482588f7f099c13587be8fa3107c3e84ad388f60d246e449d188a60f3a2a1c2ad0a86274250dc41f10891ef630684388f771eec3e482730f7910ae13b827104f223521d9c42b00ea0eca4e8ca1b13a12b3e19a89048f7709a413687ba959709bc13387cc93db1a64614822906b227b22acc4a909361562563c35306d1155e2ab8d6503010ad619082b504b52ab626785548b4b153455641038156040c0c040cf819e097a090c1210b4904e6242813892cf0d3c4b34a8781da2a1a561c32b0b1504960668125003d15162798544957311bc630450986a214246c740e386b207641a884810a7a038c1644367867a0d9a559c1d905de114252fc32f14bd034e00b801301a52ab62a58960948b0d5419d8a44955307641ac89c2953f07641ac8c5e93230d2c4c84a9b8a9a0b2a54bc0d916712a46614869913d92a3628d859095130c9452b4a8781e6223a542ca3318ba3602350c3370d3a1a8451d879c950706840d1821e95030cec1b4401188e6004252bc34b14ad29fe3078a7d8d32363a53dcc290d320af46d980b90a3609922efc51b04b90d9e1a982eb06cd13a627484ac860f0d640ec82eb14f6177c34f85a71b66157c28d830694f70bac1a88481057a062c05c811514f3115c18a853c949b0d645264a6384ee245252fcc550c22295e16c836094770cdc51d45a5851214f2075c0eb01ea1692529c4c703912936614869913ea0c544f64a458452269434e85dd13d928fe2ec869718c1176e2ed8c60802300446244a3b8ba630b461e8299186d28ce197846d01ee05e24d2c33708e6174c61689a493db0d444f64a018a9a27824d2c2b318b6162a4cec0471a3d130e261855480231a542d6867c801300240088084859711cc19b82cb0565249e01f8d3491c312041a8818a857b0d44493403d857a065401e46238682188a3b4c8e100720aa201ec03d1ace1da4173899c8ed3359c01e89a50ed222b413b88ca8ed30af41ac8768934b359c01e899c8ed307643b44623820a26946d741dd8672188a068c0d103b926764ce8a01123928b628d80b904bd280613a88f4932319fc2ca4985834a068c12e406783c2367c033825e91c30aa450d81c68f0716044c242bd807a0af447082f1132118f6213898287eb18f41fa410986820424500477f8efe1e0c00f49a59436355c15442bd934a16641a982bd06820d92511cc2d1ae527d6240835118521a644fa4a1b8552133c15649d58abe102a4d2c03d011e2642180c30112cd26464c889a5127d0c062ef83008ceb02fc33a49a584e209ac48e45098d3e177c28442bd857a21bc01e826b10cd0af615e803d13210af601e82bd134a247215ec339057a288c4ea42bd807a0af42ec86971ae2252a508cc3b186d282e0778a3693f70d5c61149f1890e30d24eac34f050609ac4ea49e193c21d0a4eac03d10ce275450842cb8bb20b2a470c9f104d609bc47049f191d609d4485498b88da262a092c125195526fe2368329131703bc0bc412b8256367a46dc8db147508f61c78c7b008208f24b8c33f037a26fa3b4c48106a20a0c164822d01c7157c08a89fa807b038c1ac803c889b11342c3c0a901310e1e19b829a83bb149412f403d81c6161c15d833f01c60c344f881b705520c3c622803d047e19ec2a48587070e262c3b4876d03ba25c44418101141527c61c3898b147527be19b8c3c8b0f0e1c4c5893f0b0e09bc17388f48b0f038c1ad833f070e038c4c58a3b036e087c187823f043a24fc4658587017e2d9c128852716d9262e1a980e28b0f017c4c540e393e20e1c2c387690eda038c0f1852313dd27c61c3858701c627c451980e293e3270c465458785ca161a4f7ca2d0b02160c25649c386a2270a2c3cc5301c508b614182c681c70e1c116893f04de0e1c11688f505ce038a165c6970b1908b617280e284570cfc08480ab0301077e4cf82031359025e04b8cc30485038e1c3833f06ca1db43b4893f143628fc0db828303ba077c33d82a9148a089426185871196262c05f8b2313de27c406d822d06422d4c256803d0a8608ac07182ca8b0f0a0c33d81b7044a130c19f82a9070e0d943b4876d02e204ec2c3822d12ee10cc41d84ad0836150c2b18bd8948b0e1c51f833f143607741b2893f04262914465898b017e2dac5b485710ce929160db833f05060aa41c383650eda04ec4bb8587107610cc20d859917b5161e0b8828301fe30d42278586947f0cfc1b28a3b947624fa50dc33f06ca24fc3b4876d147e06dc10e821f05060b24163867b0552139c50d80610a86130c01b801f095a05d41164a41806a021a51fc33f06ca28ee13788f4946f0cdc61e85d91b31001e02f8089000e034a4eec34f1b1d25c623983370a1a16344ee8970946708a4068825a945b) (ReplayFast.packedGroup 6 0x17b451e407b84722b5c1d484d700a2079c1c9862b0c5216e4332807b1ab6197401289d315a2287c153823a8473053c10482390aee2aaa11cc1e70752135c02882390c4117d62c085f48c43135c64445f589ea159a178c58109e50b0e2b48aa2829f053c52742178742194a0a7c2f10cc230c40dd814f0bea085c0f382a3136e15a44dc82c30cf2263a178c1bb029e17d434689a313760bc4310468d837617d410b84d90d1a26dc2ba89a90b0215a44dc8ae10742269c279c4f307f6159a570c1e719111a36151814e8beb085c58f85f50752013c34645f5963e30c433085f50b6e17c46368217029e079c5fc8c7b054633740278cc500520ebc1c18a0319f6109c57d83c715c1331656b857515912fe60a78bf905ce18825fcc14f163e17d42db804f042e079c5fc8a03028210da5fccadf158b0bac2cc46218c42011c18e830b15892c7e10b81e7009e3412151c58105462ab210bc14f042e2982562cd591a26090a273c5810ace0fac5fc414f958a2984189831909ce068426384e9163e294416785830b021a24256814f0d8f14e4579414f86260c641648cc50746079c2c0856707d60ffc0978bf9152a053c3634bf997f232ca662c53915bd2c7e56281bb15da26b2273c4e705912bb629c89ba89d3160c2c0837909d12b160dd84f904452a4e2c18459063e113c2238adb158a0de42a24a1989a216042a94a0f8aee26da503c569093e2af21c0c3bf0701280e1d78d4c93fb0ea41d78ac4896331ec67142cf86320c4c163421595be0e8c4dd41bb86260c64105821503760b1a0e7cac10ae22c7a0ddc21504160c4c18c81bb08020b220ddc1bb039e31ec52a83a114b107560ea83a1074a2b220eacae107562b120e7c21914c106ee10c81bb03aa073c57241d583760864676820b1a1a2a620e7c1bb0432079c6768c3104162a641e48a07049e01540e741bb842a082c1898319058e079c10582150962198c63681d509a613640dd8cea83ab079c6768c31059e0754167820b19da2e544fe8393152527f610582151516100457641bb84160de401c85830b02068434484ad151e133c0dd8aa30ca628640aa8cc4859f079c105821519da12c43318c6d1862160c22c831f089e111c0d0800119de33c41bc84f3059e151434484cf13fa2a545478cd7154527f632881d104a233dc50189fd19ae283a67bc3cb14d133c61058a5900ba293a677c3190626082c10a82c8956315c42b78ab099db198410a820b0432079c2588a608d13160c2c081a106ee134425644b18b06116418f844f088e06842588379163213442a2868896332c645458aab09b2322258cc3790b0611642c0831f089e111c0d08b190a8a12b42778ced0ae22b6a676ccfb0ae22c5a672cb1119f62b4258cc4cb099e2c6426c857715452c6632e8577162512c62588b1919d633945578a8b07962ec44fc4ceb89ae13645494ce58cba3224568852915bd2c662c1858103420ddc26884ad09da1a22576c57115491a263448abf0c4e15a455e46898aee189c2b88b1a896312c45578aed19f615dc562862715dd12c626b84b1157619745888537163112c626b8cfb09fe12c46728689151d339634486271545338e5728acd074626b266ec4b309622b5a619c4e303d219a461981428113018c107808899a308d464a4c2180c600e4105808883030cf40c04683869611943414c1b883e11842954b5181de27bc6358cdc828b051406f803101f1249e1518926969b00a410384d719a232225a3cb4716a22d32609c3cb18412d4660983ad18352d1e5a38b510746305a5a3c39f074e2d1a2f7c05d04a233642f7827a99c3013c0f780789967138c6594513877e00b42898cf899bb103c28547d98fb2366a665c47908b5330e21684388917341c245413986ae04e265cc473091231a461b4683865614ac61e864b0caa30b430a8585942e15b41b043bb8d06285a17dc41f0a9611bc1e884771b5219243258635185a0f7c2c4858505f60eec303451d86763462143c2870a42147265ac36106da10e2657c3511b1d32b623b8415091932ae6c085511b6932a61a78c3c83e701440f9412185de048218dc32f1bb10c2618d80210a1a0c24121437d930a0df2651c4811b8d323623c8c8d09193286216880898bb0cd42c44b0f9b46217a07fc0ff161d2d4e62e8da293a3162c34a860d0a55063605f818c8807120c201444b8896274227bc4f709592d3e23d8dca9647192c2474b0196022c8c06d8b5296870d4c1b24b0596862c145a747d98fb21a7a22dc45b091d327e23c8d9a992f0c3418182aa9923068464849d9867e08fc4ec824284030d2c647415180ea05420efc1df0402081455a4c19939a060a60ac5af057923964728c1507463062648c1a5047d303e2e9861116930d2c1b04b0587422d22472c3a9075e303a44cc46308c2250a3d4c8990f5209e458247a991ca1ea2645c4cb0a312c3e1e98b0e990f174c32584389903107c3e14c7f9b461eaa63acd670b3131ce23c848e98e311e420e4c6598d21622178c2f10b31316e20a841f11a11df623184610ef931563878c3f84ee1c6261ec47909811e8e23384610f4527ce1a089f3055a0aac0d089cc986b0cac3984c2b869a2b2a10ec1a10439309e39d826b0e51308e5b686ab04d21a9a5b6c27704e21c825b5c8a308e221325b3c49d094e1462587c2851a59)) (q (ReplayFast.packedGroup 6 0x19cc26a8505063a0c4c28f83c918ee094446c89f68133002452c40438012010c04c8ae881df15a457740998a6e2bca021c06100f2160c2c081a106f2051c0218acd160626ac26589db037212b40168a9909a613bc583825101322bd44d6409983de036c0278d4119c1010e1e38079063a0c4c021819b009b07c452740438376041c02180991621010e030807919f6198c3328c6d0b6e02640218029005a26c432d89de80870264259806100f20e0c02181c70386125c2678b130ca6335c5158af90542319c55b806f009a290a021c06100f20c2c2238039008600fc4d88a2b030e277c6ad80ef10ad06ee00481a115a2132c0e08a92820f0de4030858308b20c7c22784470342041c6728cfb099606e42a28b19162e0a8c0dd41078cc230c40d081071622132c0dc8aa10ca20f2450641078cc230c40838079037f0c74189819b98ee2362083c079063a0c2c189825d020e14dc1218a9d0cb609440d989b0820f018403c81068133160c645407f805a0e02004c2a7039e01fc2068cc500fe073c04c806100f207cc0cd88f707ae0f644db80091461066e0df81ce813302640cd8acd00fe01841538b090a9a15e41eb856b12ae2ad458582a10419066e0cd807f081a0e442c0844f08aa15d42b782a7136e2c6c0fa82c51545066e153809914c201fc03084d719ba066c56b81d719fe291c0df82bf03e22a8a0dfc19b037e01fa0ebc0610c4a31b43368a31001206fe2bd8abc801301e4004419b8aea01fe0e7819b00fe06fc03f807a837f15dc560419b854e29b203fc1bf01320184151807f16122c6c26b8cdd05822a8c0cd866103ad066e1608aa300ba135c2c08b95072a0fac2b384ed07f22c5203fc1bf14e201fc04c806100f20b040cd8a9903fa28a40ea8161092e023427381ef135907f60fe8acc8337066c1608a4e83370a8c66e806100f2066c298821503e20fe42738ad5092e085c0ea8a2e842b135c636866303af07c427f419b8546066c0eb81f11991075e2f88c6d03ad08365668a2903fb194c30c8b95041a13d40fe8a98841b16042b383eb058232cc54c419b8132018403c81d502c2125c160808d041a26b40cd8a98841b26ec55381f509cd01fe0df839100c201e42c0844f08aa2b2457f82a315fa01fc51281d5092e32f42b3407f8722160422a844f058a2a5403f8652841323dc2a888ec801300e4150815d001204420dfc1bf013229841518c9c837f02640df8ab115ed06fe0df81cf813229820dfc2090132073c2b881bf0966018429881df15760fe46108a8a839f13840308079191219845ca86470ae228e40e7869b133d082604c81c11599073e01c8cce837f157c0df82a3039d075e58e8adf042e28d20eac0431a8d06fe58685691639066e0f784e6813302640cd8079098e14bc0308583063a160418981a10a7206fc38d84ad09d60974083c107154d06fe29c81bf09d607bc553419b8a5e29a2083c25111cd0266576839100f21164227852f020e0f3a030c061033631ec04c8539042906fe03c8d3e81330264363819b8336018404c84b08337018404c8c7b01d727f44d383a11345018604c8079007203ac0cd8a53133a06fc57281d5011a018c03083130632058c1068aae837f01e40cd899d0072294c075806100c6023452a83a1073e2bdc0b182ce833701e404680eb00be113c00a80990b0611642c081a10336075c57284c7037e12b20ebc0eb00c20264031831306320834557816303ad066e075831300c2018c18c819b07420824106c2d3058d0826185831903ae058c0af8aab0c4e0ab20ebc09918f607520cdc0eb00be113c04c8459033629840dfc4e5079d066e189831d01d6017c031825b002a01e42c18581034212b40df8c51085503ae03c8aea81330264075819a8133075c0a3809918f62b320ebc099076231ec2c08ac9038213cc56d41c18ae215a455582a315ad06ee2b48b148337026463d89a2813306842c0858306f2026425684ef089e111c22c831f0a8a06e40a783af00f20c7418980eb133626e44da8399079209944c4825503e2158c47440eb80f22bd204cc14f07560ebc037c4cf099612cc1b783c9013201240378065133626a44d889b7131213641e389b50a0a095407582f1137103ae0cd853f092a17dc0eb4099892e0f2426784cb09660dbc1858447073a0f1c04c8039008600fc0e089a9136226dc4c489b5131a061c4c38c6707f6135428283dd077e024c4c789b91112256c3bc80530a7e03ac24a4099892e0e741e484cf099602644d489b707f615a44dc409986f201e418e84590616068432d808b0132090c00f80ff0385053e53081478342131c274407980f2053c104820d034206e426781ba809b01340a38a0283772984536857714a101e603c8a588373160c2c0837909ed01e603c81bb029e08344d68209133e16040dc85770aa626da0dcc14f041a06ec03c89ad0412267c2678a0e80f301e40a7820d14c101ee185831306ca166203cc14f00f21a2427a807b0aee15c450c8b1a80f7053c03c868909ea08245038abe80f30ea426b8051029e08240f3823900f62aac55e823b037206dc64480290cca16dc03c80db01b2273c66089f880f708e40a781e700f607cc1538afd0726051c523857116360ffc2fa4393875201445a642a78b02272211dc581155901ee11c8ad700f605040a48147143e) (q (ReplayFast.packedGroup 6 0x1be00c82bb00dd0e76307873080df01bc00686830b3226cc3b1439985c20e4e233852b06da0952199c3250665070e61486990922070c6cd433385ae0d82131cad304a6323212ac329169107de324843883970d4c0e541f588f21722016c35518bd0036006851d0059003600c84650032003400ac6950c1a31ca006c015001a00b419d835306ca0bac0428d6704aa07d4131807303ed098e63086c483eb359c2ac81f516690956630871683ef318435741ed8666262a0e5c2e51a850726241840a805b072c01681c90032126c25485530ee60aec2a58bd6839700b421b41c783da07dc0fd81e9181100b64f8800d0936072c0e3802d00de09540fa800d0936071c5f98b9904c614e438881fb17c1098e5f98b990a6e08d45f3425585e6098a016c019041a0de401686d708f60d44232848f0c9230a434c82bd0316363c2d380b9022a095437c41cb842a072c1c9802d0dc209ac36e430182da0d4418041cb839614e46b641cb85ee126c0068dad0396076410f439788d60f440798caa872700b4351420d841a00621c1c2ed18a5099619c8264841b146c1c185310a5e1df4647834508f2123c32486990b222f9454083690ade0cf410643838efa146c1c18479191e123c1a886490e0e1a64321813b0ecd0e1623c85908707146c3be82008637321c18d420d805a08321c0c333046e05ea1bbc001063a0c2c11f431f867a0d9218cc6310c9d0bf616c854d0abe0eea167c36d06c10b2e2188098858b10cc5ed42bb885a107c36642a79aee192a150cc0703d2303214ec0011a4108ee236854f1885086e6078178838328cc6c883e2803300640e041c9886e026200ec2d90a9a0cac10d401983921db4195823b003a005400680190a9a0b643bf846f0437318414e869705fa1e720e4c4a50942126c25482a705760b1439b81c904361af438f802d0dfe0cf40b78015001a1b440428073132607a41378b2905421d220e4c49b001a359c15d81c90eb6126c25487890ab615445cc42c585761c7c13a86bc85770bac153c02d0dfe0a8e19e8b42854308a40c3423b84761b443c480f303810a6661d873084730d2c11c426585ca345a109c339042509562af8d08847708ec177821b0d7a1db413c871e8477070410d876d05b20a3424d84a90aaa15345db4239864a29fc52b421b9a320cf401686fe8433158c62b85a6842f2ff40f78b3a842b0cf468c41f58a9607d2109c28305ca0ab2106c6eb18e21b72104c7bd0d2907f60db82ae83eb15343aa41d7869630f20e1c1150abe101a0dcc3571aa5026604c842908461e220a1c4bb19a103ee11982ca813307f407d80990386086460281b9041201740fe80fb03ae079c1bb8c17183e050c0fa85e316e630c466c8c12841307f404c80fb0386084c60541fd8a72070a0a1c235028507d611a8c328387070c5e941df8886060a0ebc1c30a6a14dc60e41c383720e841bb8bbe83730de45e440fb86f22f24250849b0a060ddc5e983a1177d02661bb8379013203ec29c8b4681f723941d383b1075a304204cc1b90a72026407d41b986ee0de45a3409986f20ddc04c839f074a2d1207dc37906ee2c1204ccb4107562d2a037c49b0952154a016c09906f20ddc037802d177a2f041d483a5165a2efc0e184390c9630b461b80fb02c615dc5d640fb802a0034043402d813201bc00a81d707460e7c1d08bd31666077c5d9802d01360acc30d85d30bb22dec3258697087230dc14c81c0805b02640eb83a100de0e7c5e983a31666077c5d98be5002a00345ad802d03ea186c649808716f62e240a080df01f6192c21c81c281f706e451d80fb185a06e461b84bd070907d61df853717b9077e00a800d03bd075e04c806f06f200540068bcb075e0eac5978bc903ae2ebc0efc163010d075e24d84a90aa602641bc806f179615dc5e6406f86f201bc29c8bd080df075c1d185391672126c25085030a6a079c10d8219042614bc5f58bbb173a2eac5f784b9006601742de806e83af0ddc29c8bc6833f2d4c238419d833a067c2cd41d588e631ca0e7c43f091d07162a58cb883870704542878883831af401e875a8373174c61689ef07ba30da04cc1b9093612a41bb87730aa6152c51b809917ad06ee2a480e713cd06e6206876f037211cc0b58777091a192c2e98c2d13de0acc61b8925077a18041ea8772837311e43bb419b93d624920c3c2bb1a150356031868080ef035403b414f896a13fa03fc4b900fd051e0a38b8707e22f3a0a3c3ef07da2e2a083c09916ee0f5c5bf409987b60f645e1408b823617341cb407980660e0a037c23503ee3252000cc7b0001018619b8c471249010e21686828013058c04540018002002402186c715c9010e0a78001800202641e38a68800301e404c8af50132135402184af00c201e418e83130002268c10284ff0cc230c4037819b151d01be12881b28003026402184af00c201e42898107028e261c49389b7000231b43318cfb009a15a416089b88003018403c8653131a07540378cd70ad200044dc865f0582266a0a3c061095e144c2868079040a33ec3318c6d028e249c53680610ca6284c0308079054208220a3c06100f20c741858243038a279432989c105423592083c06109f2077c67d86610ce6026426a80430a0a01e4083851f048e094446c899a820f01e4030804319f602643e080d90cc2) (ReplayFast.packedGroup 6 0x12ac2aa81a10ab905fe010817f189d04fe0d181a1027d05fe0bf833d0672113c0d8c00b002e02b421881b0851f023c299828e82ff0cf40058017015a0ce45b3817f15060a3e25581a116ba2ed45cb828f09861c9414b8be682ff0cf419c800b0036068417b8cb716ba2df41478226808b002c009801702de02b402241558a9a1ab2042c1f903d22cfa015c1a30016004c0d381a1060200ac2a4817f063a0b1c04282af02aa021a042c4010e4a1064042830108021c940ca81a70e06038c20cc26b0e710c76200802b0a920c040d08353192e0c72200c54d00550e7625181a30956159c16641eb96aa0a5c5ac417f810a0c0410e40d38ada2eea015c02b093a12ac2a9402b860200ac00581a50026069c0d0801716be29ac5db8a6d173202b40f5837b01a60c840bf8b7f052a0c7639282770e95034e0d18ba706b60d640694301810a0bac18081951846309a180c085093a12ac173855506020bac0d181a5063a0d646c9431d83462e9c069c0d316de308c127873a8603021417382c98a9a11a2151c54d0e49089e39286c301da1b6a042c08508921c3a042c02b034a069c13a8085138e271413b871906a60c8419c81b083d705bc22a40858016005c0568275010a0a8c61f408584ea09ac3898359005602144e382d303d60b9418e871883d700ac04281b18e2a127425585550a9a2d7a042c00b002e02b413a8c3f02de12740d1800b034a004c25581a703420d4c19e82ed05ca0c840428a4b149e264c2aa81eb14da02fe2a68714805700ac050844f017e06c40d082eb06020a3a0d8c2770ebd02fe050871c8057089c227870f00560b9c17587250e520c9405f81b1032a1c041ce81a3034a29ea0d8c44f0e1e00ac1758b6d0e5102fe1ac8c228057089c0d8872100560d6c38080d3017e2da2015c1a3044e2e7c0d08b91089e12740d382c9058e00ac2f18c31080100ae01581ad192a0a3425f8cbf176d06c60d082271722068c5cf844f0e1e069c1ac853d059210042f88c79036210645da4401999210045d7441983460694541852704b90c065418533011d089e11382d30346069c18082c906a60d6461187288603089c1698301094612ac2b3855f0346069c2288701025e331c33a87208603089c36182d3093a12ac0d381a106020b74392833913ad0c0636182e10e510a3e11b8233172d089e113828f01b606841198b26851f002c0098086844f027416981a3034e114422c86d3044e0a3c66382cd0dbe157c33a428f889e10c40d381a1051e0aa40aa821c851f027419c82770dc9089e22c809d05a6068c0d3845103421b8c23886e7044e055409781590dea10645c9829516f1089e19686d305a6068c0d381a1198e034c36f80bf044e2d94147830088e3113c22c843105a6087222cc459013636bc050874f0aa21dea234c54b0ea1116604d8daf093a12ac2ad81a104662e6222ac353067a313a227c2750893068c0d2827904de1ca439083551b2510c6387809d0db10c7600b80130016069418e80ad034606845ac8b5516ae0b9c1748085164207ac13b870e885707646414423883e07121ffc03d0fed0fee130898506150fc6548864887df087c0e3870e801f003c00280ae87db247c0c543e385060ba415643dd88d6180208cc119082e2b2a1edc42306fe11a41f443d7869629f21eacd81079f31a46d443bf886e2f6a1dec41709190eb623b8286874f11ec0c642a588f211842d48d80819308a405480c91b610a063248699195d086e194821a838311b407b81c080f300bc6368c79054a01e203bc04b0891008e025802300ed038607082810b960472143c4610919003600682868273003409c437d801a30621bdc00d13e5033600680cc863b00343fa4313801a2732092c00d024909160068244861700344de42f1801a0df2161c00d0a290aee0068520803f003400f41bf88ca11e461e848d05f2319203dc46513a1013653b804d00f503be2358caa81d731f405b4071866a229a026c3bf057629dc00080eb037e01c411080ef0a62013418e831304ba239c527825114d103be1d483af058614c429b8a59063a0c4c12e804d05e20c2c0778aa486170c2c1e483a68617000418e830b047e23541d68a4a85870ec452e41bf837e29dc15d80eb078e0b0c18e831304ba0134000830b133608844da82510a6e08fc1bd88d4858729dc18585991a320bac04641bf94ee03ac0268a590a620c2c29b859906be3464175808d133626d41bd85ee81df2a3c1de82c281d729dc56283cf07aa0b042278455037e264c0758a71057e158c20588f881d70ea40758af1077a03ba1eac00103f608144cb43cf8582083c046816314e215bc52e43bf857629821dec581135d0eee1078008875b08d453243a788b2113c2238455049e28220a7c4d7029d0dee0008997046a26c21bcc4b9006608d46f542bb8a7229da05ac0d7016907261948467169e05ea05ac1fb046617ea04cc00d016a0112037c06f166607bc5d1406f840a07c45944019820a365a006c019001a103404c841f0ee50036006855f057601bc1bc837b025e0722165c2e91a650aee16582bb001a105400c400d8032003423c8d9b073f1ef434f42cb8ac60aee1658774841b11e46ce400d801a1d8c1cf870706a20064230800d041a0de420f8723159630f405c81150abe158c15d439f93e201ba15dcd090ecd))))) (q (q (q (ReplayFast.packedGroup 6 0x52e63d8b9a82932e0400e8ba91a920f245b08bcf00fb08cc0178ce9166e07e406d805103a608445dc81b500bb05241c68b80804f009c5dc404f8c4e009e2bb8bf0803b009c59b805d179e013c5e2840917c612d40f483c70e4e2fb45f48251046a093c5b886510be217cc3358c790bfa33cc0a181af04f611bc017801c809f013c1278b70809f00cc02e8bcf004e2cdc03281e90352073402a804f16c200d41e38bed19b217c463c814317d214d45f1807d02962f62027c05500ba2f3c0f482491ab9009e0278bc5004e01745e781b30475017e32f8220809f013c02e8bcf03d2017c5f1828f19b219445f683cd16e10a3e01385f118f20fcc0a18b611a1e2fa2127c05d049b0f245e7423b87922dc20d9c24f00ba2f3c0f4824d02862fa40d9853517c506ce0f484d9075e06cc618823a849b013c124c5e318623364110405f80ba2f3c1e48b7103d235245b0805f04430f1c5f6405f89be1a3a02ec1e900ba017c1108249166e0e8c5e28d4916c208cc06d852f0e5e2fb2124c05f09c601740f48249178a00cc12685f118f2050c29a8be8849b33643348bed07962dc2124ccdb00bd09061e58bec84430e44110405f97c6017c1208d2507e5017e5f184e303d206a40e683a907420e9459b8bc517b2090401d807d07e6017c2f18b71186219a2120cbe316c209041d08389178908ee25a823a848312d427181e91a1a08ee33084fe846f19445b84221979e07a42fc41bb9b0221420d3ca230c95069616c8060834715ac64f416b81ee08ea086c0011a45035610780d4815b0d6415a409f86820df2047c2811af90186167848c805700ac0478061067632442868d67013e1ce43a0833108de162c34a860d18e61d1a04fc3530375018601581a50342018464882410bae0d0c04d810d015a027c37240ad821a026c042809f88e628fc1594061811e00ac110806106060d14286809f0e820cac237858b0d2e18541b082d305b22b8c39c409f84e21acc195846f0b161a5c30a836105a60b6457186ac80c3143404f81bb0686018204fc1a7034a00843a0804d013e0c841a186de80c30d1c042832902d614340d181a1124a0184345869505a616b405689ef021a0a4414a8605049209345ff852917f5027e355809f033508860478237044106ee2868021189e068c5278a7704a214a40dd42218016004c358873b04de088211bc73b0d6209bc38c82ef0e3214d454142218e32021c0d181a10a6a0882116c2f515c5023e1ac808e82bb057439842278b620af2015c02b0d4d016602c8cd90cf22f7a10ec47b0b5e0e9a10dc32f0535085e62a827904ea1ca20abc15702c61012086c74b021a1d5c3a8813f883e1a0a086c08505920b64194834b027d006e24e800b003612ac0d0810d139507be236821a837706940d38a6714d20c82056c33f015906c6173842a815b069c0d082ab03760aa2042c34b010a1afc17080ac82bb183c6148699021502160d886d302ba1bd409780850dc607ac37d408583460ba4042822c83d711940e3c32b05b20a6463041b182ba04ec37a415d8346069c0ae86d308a2049c1ad82e90df60b443718465082a0bf20aec15d05a60d24056417f98d232b20aec3eb073a045423f83490656057437182d907d9057624e84ab03421bbc2a9846b07a20c442a58411055e1a440738da082ab08cc354413f94220d82085c2bd145a36ca07dc47b085a02fe232848c815b2b74377409d88420a1a047c1a3034a364a022c353008902161818ae2808b0134042833d0672011407d82c9093a12ac2aa800b0342005c0564085808a03ec0d281a70642068411a8a48808b359c0478085034a069c04e80450641027624e84ab067a0d8c2aa82a3017e027438782f7042d02fe005801b02ba042a04ec1a303420a82047c365013a0ce4392833d0db6023c0d181a107dd023e0d181a5034e023c29687351892097434584790e421a641a781b0813b0d9419c81a3034a12ac0d0809d038e023c261852d04ba02fc1338738817f06ac0d082db0a9a300a04ec0fb093a12ac0d0832306720cf404e86d90e2a11cc2aa80bf189205fc09f409d89562a0c261800b0342005c04e86e30a9a02b6056813e813b11cc04e87570e9a10a423c8237091a31ac159409d8016068400b80ad027e055404e81ea836336fc2c9413f846e08d45b1408581f606c4113808f067a0ce409f81ef093a068c25581a10aaa02143878235180d07be0d181a1054602fc11a8b3d03de2ffa09fc49d0016006c25581a1027e32dc2aa821d054608d45ce421d8342301c10e8b84844f06c41b4421d846a089a0d8c0fb034a069c0d8832103620d940d081a3133205bc24e800b003612ac52482350e1e309409f8cb70546155410bc22716fd06c619c833d06c6087410b81b10346068429c81c6842f0d8c19c81a30956068410b81c7098606840d182c90109085e1b1821d0d4905fe04d86950b5a05ea042c085042d03ee0108c4f02fe0ce407d81a3034a06845c7828f0e4a0a5c5cb852704ce097439c42978e4a06840d18b8f0016069400d81e90466099c5d28b570e72149c178428f893a12ac2aa854d034606845d381e9173103ee19e8339093a12ac0d0828f0db21c5438785550a9a03ea147c33d06720a5c0058017150602b41474297867a0ce4005801b06c632dc14b86ac81f703ec5cc4297893a) (ReplayFast.packedGroup 6 0x18ea061c63501130dbc1ba808880ff153c03f40b786de0dd46c08551193502d607e803a815f153c0e040a786ea0dc42b18d8f08fa0fd2052c16d06ea0dcc22085e10315027e1b7837506e611ac2a583e681270cac0b6837506e6181c307868b0e6215e450b409186560d242c2408588d60212044c54b08d60f7a042c36f06ea0dcc2a58d6f0c1101fe1f2843b07d101f61148305051208fc626803f001501e61ac81d904ba057418a82d301c501de0dd884a80db30a434c822680cb10846c080ef0d2a10f4306809c80c70d641758dbc80bf0d4c29e8dc103b20c542af8a8d04b901761a5832b0d0611941b085730af2316464f405988c631ca02bc3ff12b101561a1818480a3184c3068479001b1194247400980120032027c0090271012e004809e808f0024066404580120c4a01dc009024900ae0048244803f0024185401b80120b0a009c0090575002e00f8009808a0024015827304ea1ac2004c01b002600ec00482e7001500ee24e84ab0aaa0b24253849d03422e640158235046214645f34013808a004c0d08599173a00ac11982350335006e022803b00350116022803b846200aa01bc33b158d006e10b86a4802f06ac14f4013810a1b92005c49d0016004c25580170aa60dec00d403386220f5c345402988d6009e62c8cae804b04544ea401d83562e62004c341045900160ed80ce8007000c00e8be3000a2f1400483af166e0e845e78065075600ec5ec4003803a2f8c0028bc500120ebc59b83a1179e0f1c5f6803700ca000c5cd80250be217cc335867717ea14dc5f4850519f22d844ca820b19ce2ea2012c01d17c600145e28009075e2cdc1d08bcf00062e6c1e383ab17b200941fe8b8b00b230845d44025803a2f8c0028bc500120e845e7864517520f2411b4003804e2ee40048005178a00745f183a1179e0eac5ec83af166e0dbc0cc8033005205640af8b8b1702037c05b82950bc617a42e3814502ee0f245b8802500a62d840018035012202ba014c009000a2f1400e8be307422f3c1d78b3700ca29045b08025803a2f8c0028bc500120e845e783c717da12cc0124027803a2f8c0028bc500120ebc59b83a1179e0f1c5f6806507562f64259816314822d846b58b9b004b34dc11985e70bfa1cac11d402383be064a004c025179e00dc0028bc5003a2f8c2598009166e012c5f8802718da011c5f4807f16c2013c27f86650b6e00a4011404f803a2f8c0f3820703fe2ee44938b9a809700745f18009166e00145e2802718da195c2bb865317b22ee45c08161086d00de00e8be309aa0882012c01d17c6135c0028bc500122cdc10281f317b2322426b80510cc219945ca85b70049009e33186250b6600145e28009166e00a400e8be3040a33ec03b8bed16e20f345e781f300a2135c5ec8025872a280c1f58434801300145e2801d17c600945d48037179e135c00480270096013c312866319f62fb43438b7100ae34e41ca404f800a2f1401380251752018c0258cf51702002400e8be3096631b463c865317e2013c5dc816306d6206403c8b9a809f018c00e8be314de02dc5cd8039099e127c14e404b804a2ea401b8bcf003a2f8c26b8005178a082c5cd837917d2011e29b8bf4801300745f1800903f62e6a004c1e7006e00945d48063003a2f8c0028039040600245dc8bd906d634ac06a8147020e101c4bd4037804a2ea4031801d17c6009c01b803b83f6002401c8b9a806f00945d4803718422e6a01bc027004a2ea4031803b19ea2e0446c864507fa00dc5b0803507762ee46998d44807700945d4820b1736083c5dc802700c600745f18005178a0f1c5f6861b19f603ac5c04037803a2f8c3378220804f2f6401380251752083c5dc801d0af62f8a013cbd9004e00945fb8ba8804f00745f18005178a00d401b803916c22e045cd83d902a9009600e8be303e200945e7802717622dc2013c01d17c600145e284b3004a2f3c1fc8240804b009c0128b70804f00145e2801d17c612cc02a805e804b00745f184d9000a2f141e68bed19f609443308c3103a1008e03b823a803b14e45fa40058b420012004c1e704060022002c01d1736134464c8b3700462f8c5c08025003a2e6c0138be9000a2f3c05380db1ab22d82002c0050475009e00e8b9b008e344a00ec00516e2008c5f18b81003a00ec5f480270cc631e41f98d0f16c1009e59b8be303f6009a01dcb3717c607ec017814318f2198c013c24d0752053a00ec01d17522f8c01d804f1772083c4f4400598f62e6c00e8ba900462f8c5c0802f004e091c1298bed000a2fa402e8b3701b2012a02ec02317c6329c0278bb88097008c5f18c7b173607ec5c0802f028617ac2db801d175201dc07484c507622e2c5e7806d17b1001663d8b9b003a2ea40118be3170200bc013825317da13c412381fb0992343c5b080d707e617ac2db838f000a00ec0f28b37044a03a415f8b8a804f009c59b80d900962fa468780b516c1012e0fd8143046a09f2013c0b516c200ec00e8ba907160224266802680472e040a48b7100fa2f3c0d48409166e0364012804b19aa31ec0208b9b16c207e411980930046030c12388d904222ee402e86710bca18ca011c093004a16fc2e085bb18f216d405281ad01da008a03ecb811a922d840a58ba918f601f45cd41a99752052e00e814a801300245dc41498292)) (q (ReplayFast.packedGroup 6 0x30b4137825311e605cc06e809b140a14346bf897282e701d44b4404b84520d0c1ae81710a461e0c4b8801304c20fec06580c5009605ca0c2c3b90b0d012e223804a82ff20e41388195105503ae0758167908e024c4c18433084e152c01e816389322f5a075c0eb032a02fa075c0bf012611e42328357091e19243258699185a03ac5408d6701ea0d3c2c98499143610cc5eb8539189503ae2328479091e192c61680eb01ea09ac0b0cc61122503ae1ab8c2501d504ce61b80e70a92084a05fc093017e04cc42388d312ee00f44b182d706560d24240827113220ccc4a6851b0c1e30a415e80b91b8609e4480415f88f6057604f8972826704cc0aac47908ca050e02e848e8267024c05f8133028611e441c824702aa246c11481590c9202744b9415986b22a420aac8390eca03ee23280fb0297010419a86490c961a64616814b1b65053e020833506a211942478c8f0c92192c34c8c2d0297169c62e858b0a7e136c25b850f0cb1050e4648143029609e444d414b88ca080428d8a9e828709dc4554133812611e4099814b127a0cac0a1414b874e09c4614814b12dd05160e4813981ae0ac2099c8c904e222da08ec2770f7503b64848271123502fe04980bf01da0d54469803d12c604741148a910d1604ca08ec92b11a60c1c13a8900820f00f4500896281db024c09c894c817f024c08e80ed06aa02fc083882304522a440a2414b8c92016205fc355017e08a41f880fa8293318443b4147934a192a08ec09301da047441589671852051632480591081050e04f8948823b024c08e80ed88f220546b380ec827300f44b188d312ce1774616813398c211bc4c0411d88ca03ec324864b18521a64616896711c2169c63081150abe072c499410788f20cd404f88448203293432440bf820211e4183810705ca29343248a1b017d041e08e8275020e23ba08ec913020f119415380fa820311e44558335013e234207acc61126503b6461842d08ca0492075c0eb121209d447440eb84d609bc46f40e3915609ac45b40db803601f2066c35305d60c7a049c09308f2200a049c0931005030e17080608127030c04987f081871ffc04f83311ace1fa2049c0930f6e1a0c4f88d10813f0f3c6b9405d86da017204ac2e506720a0c2ce80948127027c3f480930fbe01b434580ea813f024c3ef806d013e1f4c3458da30ff5027e04987df00da1a2c3078351013e1e943fd846f01861fc4195826d06c22b0c50b87c505a60c5a061c0930fbe01b432484811006123410a8d10813f0cfc04987df00da1a2c2e882b313de249461b809b01ce14342a48243140a0c543e282ad04da0b943f8409381861f4c04987e9066a033404f87f104e61f1416c81d902b9027e3f4880308ca027a049c0930fe209cc3e280d985060b9c07140939006119404940c381b21fa419880c301b61fc2075cd810ffd036e114835106b22aa454887c50c1e0b541b040c38186200a06cc0cd019f0d0c0b7822906b231044e1878306ee078c00d40cd8f4a033c3f8848106a203343e9822901b21fa435085950a36036c4d28a3b06060954548860e81b7177415e80b906b20982066c7a5019e1fc413980cd0f8a30a434c81d902150366194848106a20cfc4d2869d0bba18442c988e106c2157c08a82d31a65033e3d286b7148a1f4c05287e9019a014e61488e100a60af2066c4730ba21a2c1c08924813f31846168215013e1e5a061c46506aa02de11480a795223632049c35518a234441a88acb012630f2052c2e503b9027e32580fb1005014e020854d00a6004462489e70d2a037c07a85ad023a0acc2cf85ca812b177434e85a711c2024e2af8089822a072a027c57306c1010602784790082119c1ba83731bae2c8a027c78700822a143ac803d0d75010602780890e1a01043c3841102761e2a044c04f0082120404a86cf01121dac0768092812b013c02084270f0d022602786fd008210341ba83730f0e10443c586170e1a05b4240809f07ba039c34e8cdf0b4e11142218d948107020c09080810015013e020804f082a107c3c2404f8082107c0274035812a059c4ff80350015013e027847908ca0dd41b980890ec2166402e8a731b7502261ba83730c2e1c2c0b68351014a181c30081150d161a7463085930ea6157c0e5404f808210b4020841f0d95010605380d9009e11940668041011204ec08086c08113119423c837506e603ac0448617020d0226232836f06e61c2c05b87051b5e033c3844041819a119423c810101861194246864b0c9e18bc31a80db0082022206dc0e701b60dbc1b886b507661dc2061c13308ca11e406141338d061d82092c2a70919033623c80cd0f09030e061848c820f34542cc8a7281b70dbc1ba80da809f029c027408587363422027c78b02761c34240816d010a1e1a020c48506de0dc40dc8357030202540c9804f00822efc1fe8bbc81130224385410186ea0dcc0b6847b1a2903be1e981330202300206cc6fd01de1bf423c837506e6036405386f702761b52075c47b01d503be23086f0814f03bc05340cf8136033a077c46501db11bc3c040eb82da0dcc1ba84651a2903a61ae801f031d02de23580b681b7118424583e081b305b468a40d588ca05fc63040cf89120c641e040cd850e030e061864a80ff03cc03f40a7819a0bfc05340cd86ea0dc41b9847d0ac6) (q (ReplayFast.packedGroup 6 0x3e114833f1a5e08fc4ec853b001e06f403c402f81ae166453a8a150906103400a80cf0f4611d409d84790156123405c864b185a02141a48acb022a00ba06bc59917b61efc067c0d7009e0cfc067814703a9035e09d80cf08ce0514027833f04e222d413c889505060b9c0db867b0552152407384930baa174c31b864b0e7a10f46d440d3883e20fa067c015110a1a0a03bcd71083e0822032c3a117a1014623c87d8807f00fc65d404f893216645f98ca50b32005409d849917e6019453a8a7708ea119463986490c961a64616804f0a4a068c5ed8437078a327c2af80e501a6342416980b907260ac403b404f88ca31cc3248c2909322fcc0328a7514ee11d4241804f019e238415e8bdb022a02e4017c3c5005d013e23284290656035c49b8051009d03a64b2817310f503960ad80d281af11e449b845a819f192c6168271062222d2032c54d0a96254201dc42d0f2500d63da8d810f5d005601a8599002a11943df803b032211e424686490c9630a434c8c2d010a169c6d988e10abe146c08a806505d20b2c14182cd0032236468440b5888a34c201ac0b50172166400a803500c902d600a803b80d600ea01ac01508ca1efc01a80ab88f21234324864b185230b415e80858f6a0c443d8406b883e10b43ca4065893232945f9405581e60192017c055005e112a02ac403081610342af81d6806304b406b402f8a360802006c0a900190056017801500620154232822b08f601ac2468649086e033a035c40d01c9015602a846108c6256c54482710c1e27b44a14055890611ec055806b091a0154324406b890610342ff806a806300540178031086e31d4071403188ca02ac01886490906015621b85fe802b00bc00a846506a202d200ac103068600bc23d801501d2117c230846300aa060c4ad80a901fa0c9416c8a8900162644307812d0a3630a434c82bd0b4e02e42af808481d300bc00a83510b3212645f9848301d210345698c3d191a2b2c05c855f0a36045468483f70abe034c0ab8a9681d3040c072c06b019f120c23d85ff038611141e9839b019d01ae3248c72802b119408183510b3201ac1d382bd11c2005405c811504520614071840d187a32342af851b1a120e6c1fb800b01fa03941868c6e81c709645ed40ab868611141e98055030602ac088401588ca24b400a893a80d717746148c2d0c9201644b68d81129d00be09d802f00d62b9c341406b901e0126216803b8b320efa018c47900b212344b68421106d00be01d8103028205dc1f5806b01c603a408280ff1b5e16645c180a9001601240968b8d01be046c2e585c501f200bc0188b9d18f62f1a074c13f1181038e01d806b08f2231c45d8461013e0be405a406b81c62a24309860d18360164467403588ca374c1a281910252121408180ef187204146d78445015200d4005840d00d6275461e40e388ca231c00ac0151b01035e091800a819f002c0548054816b120c23c8103187203fc6d784450152002c096839b08160584201403b8206374c18681910252031c01d80b51b6d00661a18018817f286c31e884680f3043412f402b885a0e62006c0ab0015002605f8093001200ac006835500f224ac13a890105ee0c7c083889080f3024c05f80090056003410a8148801b0034495826b1299003610a807913e20034071407990ca09ac436402b83360022006c47b08ca2d3c15980d71829002604981a900120034015827710ca22ac011892a8057246c015811c801b06a4004800d012601e413c80cf04f2119429280e9169e04e41598a9f10b103a62928a9f113501e60d4800912ee2204464833702bd0036049800d04e221b44a688b7004711cc0a240098352024c01180090a4a00ac195827704f222ac03c88de8057091c4bb87651236232423c814e8013008c049802b04f20024067c9010a4a2a7a004c0930056008c0d480bf045209e4067847908ca0024247864b185a068446b4009868608a4082852305ea06dc4b88c4500120aa2067c89b11fa01640ac86488057008c0498977019e25ba011c093023a03b40d480bf012600ac1388279129a22dc474846508f6123c3258655185a185446b8c350a920b4c01180f4805706a4049800d92ee24f446483a7185219244bb88c908f60032011c10503f9007e1ae82290686040c01180e9003e00ac2268c2e8047047c07e8022835327c405f41a18a9a152c4af40838a02020c6ed41038686040a0b0c55f081a13020a4c46506aa091c0ca8479091e192432585d3185a052419c82f302c21d0c2ce88ab062a2a420b0c85310ca1bcc0a7414988ca05243a181608337147405f414988ca214c30f8148819f033c48d819908f6065446440cf88ca278c464847b091e192c2e98c2d070e318444080cf12a50666232848f18d2368a0c7c335013d05fe19a8479013d05ce1c385d30c960162020c53f0a3e19dc02041678b023212020c0410c7d0576020864081d701042d140dd86aa0cec11482b718a50346239867c817f059c07580bf012605fc05f80dd012609dc0ae809313c609e406881d911bd05760498271128a017602e805881bb024c23280eb017e03744f1896f1236368c28880a10d261a54318860d039e0f0a06ec0eb127a024c23c80dd066a057206ec46512de01643258c2d01ba31844a940dd869e246c4b7805908ca323c32785c30c96) (ReplayFast.packedGroup 6 0x22d2001c00f0012118c23c8417091a192c6168043000631fc0ca864b185a192434c8da313ba1f22001c009082e00242318479091a192c61686490d320d4c18f8d670ac6190c4ee80030a360154160802c806b00d40328d67032a11e420b84630912192c61686490d3201c40b98479082e12243258c2d0c921a644ee804e80e3277402a4065801e002201ac00f0012118c20b804308c611e4246864b185a359c01a81730182153442540498b320b12021c351023100ee4ee889e801f012400784650076022c41b400f8086003c0ca806480d70cd46b9896c80cb00ec02488c5000e245c00782470eba03ea029cc4900a61a2a02fc7a10cfa1f9202dc06510c100ee09d8049000e003c123847900761b24408814f104100ee01d8cc30c920124003800f012e01aa01dc049000e003c232803b08f2330c123805b1ace373402f86e9029d01ae03880a080bf213c0fa88be80b7192c6168649114e36e452682e5121d012600781950091005e16e832d002d0146175805e809301440248479000e2024573841c80a30124028800708c60d4423d848f1996021c02d40518092001c007847b0332118c02c86490c9630b46308a4d05ca2072024c059000e192c616804900a231fc069847900d609dc06e405180a2003c024864d0b56173c3258c2d0c921a640038c7f01a611e41aa80b305ca0a0c039805f03b202440848135027a157c0058385045e177a039c283016209d403988a905c625fc2be40b388f2118c20e8c61114102c60cc889281130d6465840498092014419e800f06aa19246148699000e23842d38a91022a157c1178088812f0d54548822f0d32169c2af8c2911c2045419e8089816a02c2028c059000e192c2e98c2d00a202246b380c280a311ec04b834908c6014204bc0b308f6192c6168007161e05cc04b40b3800e003c21683550c922a4434c8c290216095c059847b1ace0c1c0468b01019d0376650868281b70764669845681af000401040b5886e02d2044cb6b05c20222069cda319410226216847908c6123432586550ba618545b5834b06c20e4c193884880d71074451400f80d6226423c800f000e01ac483873f104e10b4246813b029622ca035c465001e001c035879301a6035c410406b801e01ac044842d01af0cd423c848d0c9230a40c6813b014311e404f88ce81130cd423c807f813e1fe2035c479000e01fc216848d0c9230a40c6813b114d019633e890e807701fc01d87a108f2123432585d303da1fe201fc0a108c60192007c03f000e118c0078479091e19243258c2d033236e41a9890305ca0a0c4fa813b113d00fe09d8463011200fc0354089801e001c23184390c96193c3268c2d0c5e173c044821d195209ac2af8809114a36e445081cb022a22a403a815106fe15c41db40898872192c616800708c6003c23c8ca90abe10743d58db9185602243e540cf883a1e6c18d87ca815b2f6c5d085310159030e6d18849114207d440440c1986e1624198884a815b09445ea40258d3230a42418ca311c2169c229802480df1094037401985ea0062055c40f0759027620983968133001c004409186b206c203fc0070f9d0186195806080a30cac21680c2809b152c43f400f809a01fc09d889900a222cc23c8199001e227a043c64b010e1952028c47b091e192c32a8051010f30b430a809080ff013423c89390332003c482406f86fe01fa036c50d14090136036806f068e0132036c46508f2123c324806d010d025e0038038810f04ec23c88c50332003c451406f88ca04ec043809707d601ba04bc05d1021022e23c8142810f04ec41b880f08c608743c8406f869211ec24786491852062c32a86150c9630b415880c102da0cac2c48c350496182c2a0829301c100e601c87ec80cb06646d18511087e35a202dc8370332207a026c32b085a0b8465a403983321f32017c21f044600e4043402184520192003c00f000e01341aa822906760084176812f042a059c02d801b005e2882026c00f000e0134010c02113420c2202acdb90fad00d66dc87ae800f003c28e800f1ace001c035846508f2329424681bf0c92192c34c8c2d027601bc2c780350e46094c3c687dd00aa1f5a037cc8d1b660d3c3d64037886e2cc2003c007006e003a034c35302cd01960f0806501320c82003c007001e0e0c034405b83c6016a017c229067600ba034c00f000e1cb4026c04d18a608a419d82b901ba02b40c38dd5079a00b2032c28b03c6036a01fc42d083e2b9c10e8828800f003c01f808b000e0cec63a85370a7204ec04b806500d201ba045c03f001e0cec0458d190119022e01f800f067606e463a853900ca01bc46c83531a320d9415f82c11ba9019623c8465091e192c6168db911c6087444b4007800e185c046403f801e00fc19d8b4280b71594166404f98c221a2023cc6112b500fe175800e805f318c01f823e802b2dd45928b2b029a2cc2007c02f001e1fbc20f80150f3e011c3d8847b0389003e2cc802f009e0cfc00a805b0452148c2928a75047a003c5e3847514ea28540718535078a03a40328be480b70054023802f04b20272023c599005e013c0c483eb04b22f6c21b8141032204a402383cb07922e345c18bef17a2037c02d84dd0115027621c8649185202741d3886b00ee24ea04ec84d00ee231a042c09d18d6151a03cca770fb5)))) (q (q (ReplayFast.packedGroup 6 0xe2003c007011e0022003c00f000e00e2034c0d5013100fe232803e80c300ec3c74001820a000202ec06b1269000e0a08002809b13f416d857e807f0a9c2474039807e27c402688a90072017410a886280bb002c488873301aa014a026c03f009a017410a803880bb11ec00583d508f6108c42e404d807208544f88061007f00e410a803f13e2002c026806908f6373423286ed00b901a600589f1007e01343f387a30c3e3182026c7b5015e23044288a3f1ba100fe4f8800b016600fc20f82a5117900fe23d818e807301340058039121a24644f888a308f60f5201cc04d04b201344f88069007e00e2034c04d13e2002c23288c5129e11ec092405d88f608740a7404d809a01740f5800b065611ec04f8910809b01744f888a708c602c4005804d1141017602e800b13e201a423d832703d6027c4ad406984ee1eca026c32508f20d2c0d2403582760022005c28d006a01c403f8477001611941f58c5b009a1232005c46500150136324869913ba025a005c28d006a01fc04b834d00cd00061a082f50016000430e403582aa0132005c2f506820a0c090803502560424005404d80fa0364026406180ee2122026c03b009a01840ca8dad00710136034803b01220134044807908f637344424079883e02d2026c061032a013403c8039807211ec3d8404d807601a40268091820a0d0414182e90ed10136044847b08ca12343258c2d00c201341aa80a2809b02446e7804d18b9024648c8d7110bd0226030807d88f200ec0ca8dad118e063c451406181220224048807d08f60cac232806105be027c3e1409180fa11ec13c827701422372044c7d104e6320203ec35f032a1ea2034c03b05d201a2030c47b0692018203ccdad007501a601d807902d201f45ed812f00d101f60ee859880f3077403c403582ea00d203cc40d032a11943d4847b02021232039c28d00e602942cc8078807700ec003828d00e6359c50a8c410866286c52d407b8002022201dc003051a01cc12380b9001e286c01d4041801e01f4056403b88ca024423c816d091a192c1a88c2d191a30f426d803b066a01ec2c4819d0a1e12dc02040b9851a0654039c07f00e601aa05ac429124101fe6b3807e816711e419a81a702250246404817f102501fe00480b3016a01ac03f809908c6087404882690fa101fe05980b508f601ac195827100fd02d603580b308ca087404c847b007102ce0aa807100d6001c56c87b08163107c45440af88ce118442840ad80062052048c34d04c501ae03580ad0a3a0242035c09700e222bc23d806b125902b604b80ad120501ae195806a815b01c4457847b066a01aa053c2811959025e6b38465011601c404b893b01320bec49c40a385060b944fa81f681430cac04f4097916211ec49d8acf013d01c64f880710123003c001882710560bec4144085810a1f9a043c00700e6002203ec46500cd01c64f8807080e7277434f860d1af901c609d800914360e7c4ee406b813e24c2032ccad00ca1922034c4150011019e6568a7d0c91019634c820c80bf09fc4fa40558282015202dc30f062a0bbc163405186a230a434c82bd11c202e408a8dc30b2e014202ac41b017d011e16c804680a30d6406d404f85d20a0c311404b87a21044057404785be23c201dc5631045007600e804713c600ec00e8047108611bc3cc803d106a08a41aa80a7102d011e421882d008e1e6401e883508de0d3c630868b0d32363c50e4047908611bc41688170f3200f441a80438bb6259a00ec03b008600ec42188250a22007440380a315350076412828d067a1534066881b0aae126400e40439ace20d201dc83b10861e6401e8835007611bc0e38c6104ee205c34a88250b5a008410d8806807720ec3cc8271105900b633f8d9a80071194045802d008e000c007804f0076010c324864b0d3230b40288d6700d6277448b804b127101466c782f90141013e6b3896e808f003c001804f0076192434c864b185a11e46c782f9013e011a027c47912ba01262168124805b11940248003001e013c016888a809f00ac024c46500060124027803b0c92192c34c85d3185a014443e89dd0566249449c809b0a1a34bc1c0891680a3105c0288563037e152c44440518076192c3248699185a174c6c782f9026605e2027c03b0c92192c34c85d3185a014433e89dd066e013c4a7405181aa21ca027c67d02f624bc04d89250a1a318c02d874300bd0126001800f12de003c001888b08f210b42e4848d12ba192c141833905ca1672010c35b068605c41148020807711dc1de4035845e0222016c4170ac6075a010c02102ce145c00d8013144d0086114835b068605bc626823f06ee02a4010832104b6032c03e4003801e000c00484170091000e01a800f001200b400181951ace118c23c8417091a192434c819913ba0354481400388c6003c004804308f2105c24686490d32000c01683530c9a16ac2e7864b185a0cf401d80b305ca0a0c03980510122157c2c8851b00ce199c2a1403b88c6010c23c8417091a192434c8199007500b60168195005a003c6b38357063e002402782fb01aa24c2027c417090e064c21982bf015900b6007800908c611e420b848d009e08a41aa86490d320cf40b780690c86146c01681e30036318c1bb823f01520082027c46308f2002420b848d0c921a6402189dd05f6) (ReplayFast.packedGroup 6 0x3c05a851d00b2027c3488637005601bc00640178026005c00d808a802f027c2a683310026085402c80cd00ca009422f858900561a440798603002d009600980cd00ca027c2a6821500b2337c07380170c061a44007401f819a01fc0448275014d003600f800d00f200940478a0b016500960068079007a14740cf802c801b0094051802700620d5400380ad007a015c237800d016e00b2006c03b005e360c22e868b18521a640064027807a00940518007015a00ec02b846f008500961af801f807600bc005400d890200ec0c680310216076413a8060801300240248c490d2a16b400680d101810036006800900923124345869906a61a4431b82ed1a320c1400f80c30432169c0138046803f185c00f400d8012012401f802914bd0026146800b000e032c00480c3004a030428e80c9042a0032012c33109020d440b680bf0a12011c1a9804b0d161a446148699004a173c31682bd031636cc2d380310722013c05e80bb022e136c2b08075085e01041da846f008a03c427d808101d60bac0ae850700bd012e6c080b0803f011c0b580b0802b00bc009c01507d6004c053806b019e012c029809e802b0054026806b0126099400f809e8097012c00ac02b000202e403582550c22174c0268bbb137e00541748058809b16640358013014e012c04f80cf0432014a025c013014e02540354027825e3582009c06b002602e41948001009a009c2b18034803f012c015401380a2027c035847318c21a2c34c8013003d014617289fa80272774009404d88fa004a022c54d009a1622001c10f0932000c5bf4039985a3604038402986960d3c01f40239416008a00fc1950195006656e802a802b02e4015801500d603dc04f4015800201ac0f7802a802704ec049400d809200bc4f0854d00b90026017805c800f04ec1ab8d1d0012001c09881370d0a00240038131026e007400c8181001a3334219801505ca004a00cc1370012001c00e80c7008a004e219805501a6058a000c00101aa004c02c82d9005e0262009c00b000200bc16f806505a627c405380d90196004c134808a80270a0c19f81b70cf618742a4806c800302e4000802f0071000606a80a505a6007c000835903b2049c5598a7900b60a2c0628dab0106004a000c00100f602e401780970152120402885d10031007e06a80a5017200040178097003e03544f880a4803f00fc03d80b90152259c2ee85d3003328cc014400180160064000801f007d035617082dd012e00bc05c409b80fa0124134807a80db0414073802f005601ac05a803b08da0f6c19b86390c6e1764348817d0b1a026c036400380062a1a00ec0030039015e001805681a7000c2d240cf80061ae2065c0030fc10326001890a8187000c45c40c1800620b205fc0030e8902e600187f2816b000c3fe40b3800625f2058c003129502be0018890815b000c46640ab80062152054c0031195029e00187b8814b000c41d40a3800625aa050c0031229027e00187ea8133000c41a409780062552048c003100d023e001883c8117000c3ea4089800622b2043c0031251021600188f08103000c475407f8006227203ec00310cd01ee001888280f3000c443407780062232039c00310f101c6001888e80d7000c3d340698006216a033c00311fd019600187c680c3000c47d405980061e62027c003128d0126001886e808f000c4a6403f800624fa01ec00312f100ee00187f68063000c4a0402d8006248a00cc02d000e0bd400c810500120a146d7810301520034018808102c900e6001804712aa0b6c47a402d842a002a007c003001e1faa005c003093216942cc8bf2800f001c016800b0002013a003c003000e08544aa8003000e1fac531802d8036002a013c34b0059002e00180070016017401787e0801727c410a8007004e0d04082828307c6000c2a48007004e00e4195803d0006002a01cc0030fe6007c00c88da805f000c01e402b80062002014c00312e9009e0018955000609c43f540238006258200fc003123a09ac3f9400793e2001a007cd811001001e11c8215000d002e3dc800300522002003c00311960cc42a6802708d625d2001c00300e6002a001c003003e008c23c800f000e00fc0244023803e11e4003803f010a0182007c00f000e00fc04c801f005e01642078832803f007c01f800700062012007c007007e008c0078467011602640078007007e20bc5a889508047008c001882f04ee2072011c00f000e00fc030802b0fc5003e01f801f02aa21c2003c0390a3a00e401d800f02e600fc003894f0046278c45f400f8076119c007803f00ca1f8a02cc099082e00ba024cdcd103900ee01f801f10ea001c00f803f08c2003c0cb80a7109500be00380990676051c28540218a7200ba00fc003003e00ec01f84650042022c4174021803e00ec01f8831000e0d5400f803b007e11e402c81990c9220741148a910042203201fc479007d007e034801f06961194033800e803f001c01c8049003e08a41a1816f042a22ec08282e900f61872024c0070072007c232800f054e0122034c465014e003a00dc34302de0324292822906b2059c62f81e301ae006c11f404185ba054a007c0990071001e038800f000e01ac0348041101501a6007806b00d200e2024c0590156233a020c46508f20122007c007001e0d3c020400f810e)) (q (ReplayFast.packedGroup 3 0x9cc02480d900d10056001807b05b2000c03d834b064e0d8401c86108007000c4f88091027602bc6b38073013a01c2001c01500e6009c28e80030121009e055807d000201dc6d180270d16149434c85a704ea157c0318068804f01241358000802f005c0394025818609bc03f4023801e002c28e89f1042a034c011826b04ea00244f08069060e02aa011c0a1010e2a1403e400b801e002a004c00900b90036217800c803301d4006400381a6000a00bc02f0045004e039823900f5003e0178001801e02e4000802b006600d2000c00f000202e405383490031003e6b3800b0026033400b80cb001e022c1338064801f) (q (ReplayFast.packedGroup 2 0xe001801c800b000400e80050007003c00b80110005001600e800b000a00040468019001a00da002c52506ce076417580050041004e003801e8007000c000802f002a02ac09d8013015d00560018001002a01f403d827100922aa413c8068802b000c1188015032a026a00ac003002a01cc03d80ab04d2) (ReplayFast.packedGroup 1 0x10046000c002800b000e004c066801b004900160008023000a003c004800d0002003c4b3826f0bba019c0428c2d1571003600580cd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19823 : (runProg 6 (evenMask 217) (s19823,get4 s19823 0) p19823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s19823 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1006 24),Z6142,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2235,Z7516,Z2235,Z2235⟩,Z3555⟩,⟨⟨Z175,Z5142,Z175,Z175⟩,⟨(R Z1278 u27 27),Z6368,(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u63 (R u45 Z2398 45) 63),Z3854⟩,⟨⟨Z491,(R Z5403 u112 112),Z491,Z491⟩,⟨(R (R u29 Z1483 29) u61 61),Z6654,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u120 Z2667 120),Z4194⟩,⟨⟨(R Z718 u80 80),(R (R Z5802 u102 102) u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1735,(R (R Z7200 u16 16) u80 80),Z1735,Z1735⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4603 u102 102) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4957 u102 102),Z35,Z35⟩,⟨(R Z1038 u88 88),Z6198,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2255,(R Z7829 u64 64),Z2255,Z2255⟩,Z3639⟩,⟨⟨Z263,Z5209,Z263,Z263⟩,⟨Z1347,Z6436,Z1347,Z1347⟩,(R u113 Z2513 113),Z3886⟩,⟨⟨(R u91 Z541 91),(R (R Z5466 u100 100) u106 106),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1499 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u120 Z2817 120),Z4314⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5990,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,(R (R Z7416 u16 16) u80 80),Z1821,Z1821⟩,Z3320,(R (R Z4759 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5023 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),Z6270,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R u45 Z2312 45) u61 61),Z3735⟩,⟨⟨Z317,(R Z5240 u106 106),Z317,Z317⟩,⟨(R u91 Z1395 91),(R Z6532 u64 64),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u49 Z2532 49),Z4055⟩,⟨⟨Z565,(R (R Z5546 u100 100) u112 112),Z565,Z565⟩,⟨(R u93 Z1532 93),Z6839,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2902 49),(R Z4386 u102 102)⟩,⟨⟨Z929,Z6036,Z929,Z929⟩,⟨(R Z1946 u40 40),(R (R Z7447 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3385,(R (R Z4789 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5093 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),(R (R Z6328 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2330 45),Z3793⟩,⟨⟨(R u1 Z420 1),(R Z5322 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1432 60),Z6576,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2589 49),Z4136⟩,⟨⟨Z607,(R (R Z5633 u106 106) u112 112),Z607,Z607⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u63 (R u60 Z3000 60) 63),(R Z4527 u106 106)⟩,⟨⟨(R u91 Z979 91),Z6086,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2158,(R (R Z7476 u16 16) u80 80),Z2158,Z2158⟩,Z3467,(R (R Z4821 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4922,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,Z6150,Z1017,Z1017⟩,⟨Z2240,Z7582,Z2240,Z2240⟩,Z3595⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z5158 u102 102) u106 106),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6394,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R (R Z2456 u40 40) u64 64),Z3868⟩,⟨⟨Z502,Z5425,Z502,Z502⟩,⟨(R u93 Z1487 93),Z6664,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2708 113),(R Z4219 u102 102)⟩,⟨⟨Z724,Z5960,Z724,Z724⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z7301 u16 16) u80 80),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4656 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4972 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z6212,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u60 Z2259 60),Z3649⟩,⟨⟨Z281,(R Z5215 u106 106),Z281,Z281⟩,⟨Z1354,Z6494,Z1354,Z1354⟩,(R u113 Z2518 113),(R Z3992 u72 72)⟩,⟨⟨Z545,(R (R Z5489 u106 106) u112 112),Z545,Z545⟩,⟨(R u29 Z1503 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u120 Z2868 120),Z4326⟩,⟨⟨Z883,Z6004,Z883,Z883⟩,⟨Z1828,(R (R Z7421 u16 16) u80 80),Z1828,Z1828⟩,Z3331,(R Z4768 u72 72)⟩⟩,⟨⟨⟨Z88,Z5058,Z88,Z88⟩,⟨(R u24 Z1149 24),(R (R Z6294 u16 16) u80 80),(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u109 Z2317 109),Z3758⟩,⟨⟨(R u103 Z342 103),Z5262,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u91 Z1408 91),Z6544,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u113 Z2554 113),(R Z4085 u102 102)⟩,⟨⟨Z579,(R Z5566 u106 106),Z579,Z579⟩,⟨(R u29 Z1556 29),Z6849,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2946,(R Z4404 u112 112)⟩,⟨⟨Z933,Z6046,Z933,Z933⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z7454 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3422,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5102,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1203 24),(R (R Z6336 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2334 45),Z3810⟩,⟨⟨Z460,Z5334,Z460,Z460⟩,⟨(R u91 Z1442 91),Z6584,(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u113 Z2604 113),(R Z4153 u102 102)⟩,⟨⟨(R Z616 u80 80),(R Z5711 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7071 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u60 Z3054 60),(R Z4534 u112 112)⟩,⟨⟨(R u24 Z990 24),(R Z6098 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2162,(R (R Z7481 u16 16) u80 80),Z2162,Z2162⟩,Z3493,(R Z4832 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4928 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,Z6170,Z1024,Z1024⟩,⟨(R u60 Z2245 60),Z7735,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3615⟩,⟨⟨Z194,(R Z5178 u112 112),Z194,Z194⟩,⟨Z1310,Z6414,Z1310,Z1310⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3876⟩,⟨⟨(R Z509 u106 106),(R Z5436 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1491 93),Z6676,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u62 Z2754 62),Z4256⟩,⟨⟨(R Z772 u80 80),(R (R Z5970 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,(R (R Z7400 u16 16) u80 80),Z1765,Z1765⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4982 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z6224,Z1095,Z1095⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3675⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5224,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1358,Z6508,Z1358,Z1358⟩,(R u49 Z2524 49),(R Z4006 u72 72)⟩,⟨⟨(R u91 Z550 91),(R Z5514 u106 106),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6786 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u120 (R u104 Z2874 104) 120),(R Z4336 u102 102)⟩,⟨⟨Z906,Z6012,Z906,Z906⟩,⟨Z1838,(R (R Z7437 u16 16) u80 80),Z1838,Z1838⟩,Z3351,(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5066 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1155 24),(R (R Z6308 u16 16) u80 80),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2321 109),Z3762⟩,⟨⟨(R u103 Z346 103),(R Z5292 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1412 91),Z6552,(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u113 Z2558 113),(R Z4104 u112 112)⟩,⟨⟨(R Z590 u16 16),(R Z5601 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6868 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u62 Z2965 62),(R Z4442 u106 106)⟩,⟨⟨(R Z958 u27 27),Z6062,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u45 Z2084 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3451,(R (R Z4806 u72 72) u106 106)⟩⟩,⟨⟨⟨Z141,Z5116,Z141,Z141⟩,⟨(R u24 Z1209 24),(R (R Z6344 u16 16) u80 80),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 Z2338 45),Z3817⟩,⟨⟨Z473,(R Z5347 u112 112),Z473,Z473⟩,⟨Z1450,Z6596,Z1450,Z1450⟩,(R u113 Z2614 113),(R Z4163 u106 106)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5720 u102 102) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7080 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 Z3061 60),(R (R Z4563 u100 100) u106 106)⟩,⟨⟨(R u24 Z996 24),(R (R Z6112 u16 16) u80 80),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2199,(R (R Z7486 u16 16) u80 80),Z2199,Z2199⟩,Z3500,(R Z4853 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4942 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z6184,Z1031,Z1031⟩,⟨(R u60 Z2250 60),Z7776,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3632⟩,⟨⟨Z244,Z5197,Z244,Z244⟩,⟨Z1323,Z6428,Z1323,Z1323⟩,(R u113 Z2508 113),Z3880⟩,⟨⟨Z519,(R Z5457 u106 106),Z519,Z519⟩,⟨(R u93 Z1495 93),(R Z6700 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2785 u102 102) u126 126),Z4270⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5978,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1808 103),(R (R Z7408 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R (R Z4746 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5006,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6252,Z1114,Z1114⟩,(R u45 Z2297 45),Z3715⟩,⟨⟨Z300,(R Z5230 u112 112),Z300,Z300⟩,⟨(R u91 Z1390 91),Z6518,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u49 Z2528 49),(R (R Z4029 u72 72) u112 112)⟩,⟨⟨Z556,(R Z5533 u102 102),Z556,Z556⟩,⟨(R u93 Z1527 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 (R u104 Z2883 104) 120),Z4370⟩,⟨⟨Z923,Z6024,Z923,Z923⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7442 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3359,(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5082,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R (R Z6316 u16 16) u80 80),Z1193,Z1193⟩,(R u109 Z2325 109),Z3767⟩,⟨⟨(R u24 Z359 24),(R Z5317 u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u60 Z1426 60),Z6562,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2579 49),Z4126⟩,⟨⟨Z600,(R (R Z5612 u100 100) u112 112),Z600,Z600⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6935 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R (R Z2996 u106 106) u124 124),(R Z4451 u112 112)⟩,⟨⟨(R u91 Z967 91),Z6078,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2151,(R (R Z7472 u16 16) u80 80),Z2151,Z2151⟩,Z3458,(R Z4815 u72 72)⟩⟩,⟨⟨⟨Z164,(R Z5122 u112 112),Z164,Z164⟩,⟨(R u24 Z1218 24),Z6350,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u63 (R u45 Z2385 45) 63),Z3823⟩,⟨⟨Z480,(R Z5376 u100 100),Z480,Z480⟩,⟨(R u29 Z1468 29),Z6636,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2628,Z4168⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5756 u100 100) u102 102) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7195 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z3068 60),(R (R Z4593 u102 102) u106 106)⟩,⟨⟨(R u24 Z1001 24),Z6128,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2220,Z7495,Z2220,Z2220⟩,Z3545,(R (R (R Z4869 u72 72) u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4889 u72 72) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1007 24),Z6144,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2237,Z7519,Z2237,Z2237⟩,Z3566⟩,⟨⟨Z181,(R Z5143 u112 112),Z181,Z181⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6378,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3860⟩,⟨⟨Z496,Z5418,Z496,Z496⟩,⟨(R u93 Z1484 93),Z6656,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2678 u100 100) u124 124),Z4202⟩,⟨⟨(R Z720 u80 80),(R (R Z5838 u106 106) u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1736,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1736,Z1736⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4960,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),Z6206,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u60 Z2256 60),Z3642⟩,⟨⟨Z267,Z5211,Z267,Z267⟩,⟨Z1348,Z6440,Z1348,Z1348⟩,(R u113 Z2514 113),(R Z3980 u72 72)⟩,⟨⟨Z542,(R (R Z5468 u100 100) u112 112),Z542,Z542⟩,⟨Z1500,(R (R Z6733 u16 16) u80 80),Z1500,Z1500⟩,(R u120 Z2820 120),Z4316⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R (R Z7417 u16 16) u80 80),Z1822,Z1822⟩,Z3325,(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5024 u102 102) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),Z6276,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2313 109),Z3737⟩,⟨⟨(R Z323 u39 39),Z5241,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u91 Z1396 91),Z6534,(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R u113 Z2550 113),Z4062⟩,⟨⟨Z567,(R (R Z5552 u102 102) u106 106),Z567,Z567⟩,⟨(R u93 Z1534 93),Z6841,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2921 113),(R Z4388 u102 102)⟩,⟨⟨Z930,Z6038,Z930,Z930⟩,⟨(R Z1948 u40 40),(R (R Z7450 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3395,(R (R Z4792 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5095 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R (R Z6330 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2331 45),Z3794⟩,⟨⟨(R u65 Z434 65),Z5327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1433 60),Z6578,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2591 49),Z4138⟩,⟨⟨Z611,(R Z5638 u112 112),Z611,Z611⟩,⟨Z1645,Z6956,Z1645,Z1645⟩,(R u63 (R u60 Z3005 60) 63),(R Z4528 u106 106)⟩,⟨⟨(R u91 Z980 91),Z6090,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2159,(R (R Z7477 u16 16) u80 80),Z2159,Z2159⟩,Z3488,(R Z4827 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4923,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z6154,Z1018,Z1018⟩,⟨Z2241,(R Z7617 u64 64),Z2241,Z2241⟩,Z3596⟩,⟨⟨(R Z191 u100 100),(R Z5159 u102 102),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6408,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R (R Z2457 u16 16) u40 40),Z3873⟩,⟨⟨Z506,(R Z5426 u112 112),Z506,Z506⟩,⟨(R u93 Z1488 93),Z6668,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2731,(R Z4227 u106 106)⟩,⟨⟨(R Z747 u16 16),Z5962,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7305 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4675 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4973,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z6216,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2260,Z3651⟩,⟨⟨Z290,Z5216,Z290,Z290⟩,⟨Z1355,Z6496,Z1355,Z1355⟩,(R u113 Z2519 113),(R Z3994 u72 72)⟩,⟨⟨(R u91 Z546 91),(R Z5494 u112 112),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6782 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u120 (R u104 Z2869 104) 120),(R Z4332 u100 100)⟩,⟨⟨Z894,Z6006,Z894,Z894⟩,⟨Z1832,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1832,Z1832⟩,Z3333,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5060,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1151 24),(R (R Z6296 u16 16) u80 80),(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u109 Z2318 109),Z3759⟩,⟨⟨Z343,(R Z5263 u112 112),Z343,Z343⟩,⟨(R u91 Z1409 91),Z6546,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u113 Z2555 113),(R Z4095 u106 106)⟩,⟨⟨Z580,(R (R Z5567 u106 106) u112 112),Z580,Z580⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6850,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u62 (R u60 Z2958 60) 62),Z4426⟩,⟨⟨Z934,Z6050,Z934,Z934⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7455 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3424,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1204 24),(R (R Z6338 u16 16) u80 80),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u62 (R u45 Z2335 45) 62),Z3811⟩,⟨⟨Z465,(R Z5335 u112 112),Z465,Z465⟩,⟨(R u91 Z1444 91),Z6586,(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u113 Z2605 113),(R Z4156 u102 102)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5712 u100 100) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7076 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u60 Z3055 60),(R Z4535 u112 112)⟩,⟨⟨Z992,Z6102,Z992,Z992⟩,⟨Z2189,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2189,Z2189⟩,Z3495,(R (R Z4833 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4930 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z6176 u16 16) u80 80),Z1025,Z1025⟩,⟨Z2246,(R Z7740 u64 64),Z2246,Z2246⟩,Z3618⟩,⟨⟨(R u1 Z195 1),Z5193,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,Z6416,Z1311,Z1311⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3877⟩,⟨⟨(R Z511 u106 106),Z5437,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1492 93),Z6680,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2757 u56 56),Z4258⟩,⟨⟨(R Z773 u80 80),(R (R Z5972 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1788 u39 39),(R (R Z7404 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4742 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4984 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1107 24),Z6226,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3707⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5226 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1359,Z6510,Z1359,Z1359⟩,(R u49 Z2525 49),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z551,Z5515,Z551,Z551⟩,⟨(R u29 Z1508 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u120 Z2877 120),(R Z4341 u106 106)⟩,⟨⟨Z907,Z6014,Z907,Z907⟩,⟨(R Z1840 u40 40),(R (R Z7438 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z3352,(R (R Z4775 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5067,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1158 24),(R (R Z6310 u16 16) u80 80),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2322 109),Z3763⟩,⟨⟨(R Z347 u72 72),(R Z5298 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1413,Z6554,Z1413,Z1413⟩,Z2575,Z4122⟩,⟨⟨(R Z591 u16 16),Z5602,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z6886 u16 16) u80 80),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4443 u106 106)⟩,⟨⟨Z959,Z6064,Z959,Z959⟩,⟨(R u109 Z2122 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3452,(R Z4807 u72 72)⟩⟩,⟨⟨⟨Z158,(R Z5118 u102 102),Z158,Z158⟩,⟨(R u24 Z1212 24),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u62 (R u45 Z2339 45) 62),Z3818⟩,⟨⟨Z475,Z5367,Z475,Z475⟩,⟨Z1451,(R Z6600 u64 64),Z1451,Z1451⟩,(R u113 Z2615 113),Z4165⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5732 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7157 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u60 Z3062 60),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨Z997,Z6114,Z997,Z997⟩,⟨Z2209,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2209,Z2209⟩,Z3501,(R (R Z4854 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4947 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z6190,Z1035,Z1035⟩,⟨(R u60 Z2252 60),(R Z7781 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3633⟩,⟨⟨Z247,Z5202,Z247,Z247⟩,⟨Z1327,Z6430,Z1327,Z1327⟩,(R u113 Z2509 113),Z3881⟩,⟨⟨Z534,Z5458,Z534,Z534⟩,⟨(R u93 Z1496 93),Z6704,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2787,(R Z4276 u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1809 103),(R (R Z7409 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3317,(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5007 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z6254,Z1140,Z1140⟩,(R u45 Z2298 45),Z3719⟩,⟨⟨Z302,Z5236,Z302,Z302⟩,⟨(R u91 Z1391 91),Z6520,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u49 Z2529 49),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u91 Z557 91),(R Z5535 u106 106),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1528 93),Z6803,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u120 (R Z2888 u88 88) 120),Z4378⟩,⟨⟨Z924,(R Z6028 u64 64),Z924,Z924⟩,⟨Z1930,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1930,Z1930⟩,Z3373,(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5083 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),(R (R Z6322 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2326 109),Z3769⟩,⟨⟨(R u24 Z365 24),(R Z5318 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 Z1428 60),Z6564,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u49 Z2586 49),Z4130⟩,⟨⟨Z601,(R (R Z5618 u102 102) u106 106),Z601,Z601⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6940 u16 16) u80 80),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R (R Z2997 u106 106) u126 126),(R Z4452 u112 112)⟩,⟨⟨Z968,Z6080,Z968,Z968⟩,⟨Z2152,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2152,Z2152⟩,Z3460,(R (R Z4816 u72 72) u100 100)⟩⟩,⟨⟨⟨Z165,(R Z5138 u100 100),Z165,Z165⟩,⟨(R (R u24 Z1223 24) u56 56),Z6358,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,(R u45 Z2386 45),Z3824⟩,⟨⟨Z483,(R (R Z5377 u100 100) u112 112),Z483,Z483⟩,⟨(R u29 Z1471 29),Z6640,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u60 Z2642 60),(R Z4170 u112 112)⟩,⟨⟨(R Z695 u16 16),(R (R Z5768 u100 100) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7196 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z3072 60),(R (R Z4594 u102 102) u106 106)⟩,⟨⟨(R u24 Z1002 24),Z6130,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2223,Z7497,Z2223,Z2223⟩,Z3546,(R (R Z4870 u72 72) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4908,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1008 24),Z6146,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2238,(R Z7551 u64 64),Z2238,Z2238⟩,Z3589⟩,⟨⟨(R Z188 u72 72),(R (R Z5150 u100 100) u106 106),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u93 Z1286 93),Z6382,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2421 109),Z3861⟩,⟨⟨Z497,Z5420,Z497,Z497⟩,⟨(R u93 Z1485 93),Z6658,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2682 49),Z4203⟩,⟨⟨(R Z721 u80 80),Z5954,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1737,(R Z7291 u64 64),Z1737,Z1737⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4961 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),Z6208,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2257,Z3644⟩,⟨⟨Z268,(R Z5212 u100 100),Z268,Z268⟩,⟨Z1349,Z6444,Z1349,Z1349⟩,(R u113 Z2516 113),(R Z3986 u72 72)⟩,⟨⟨Z543,(R (R Z5474 u102 102) u106 106),Z543,Z543⟩,⟨(R u29 Z1501 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u120 (R u103 Z2823 103) 120),Z4318⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5994,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,(R (R Z7418 u16 16) u80 80),Z1826,Z1826⟩,Z3327,(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5036 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z6278,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2314 109),Z3741⟩,⟨⟨Z340,(R Z5259 u102 102),Z340,Z340⟩,⟨(R u91 Z1406 91),Z6536,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u113 Z2551 113),Z4072⟩,⟨⟨Z568,(R Z5553 u102 102),Z568,Z568⟩,⟨Z1553,Z6842,Z1553,Z1553⟩,(R u113 Z2933 113),(R Z4401 u112 112)⟩,⟨⟨Z931,(R (R Z6042 u16 16) u80 80),Z931,Z931⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z7451 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3413,(R Z4793 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5096,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z6332 u16 16) u80 80),Z1200,Z1200⟩,(R u62 (R u45 Z2332 45) 62),Z3799⟩,⟨⟨Z455,Z5329,Z455,Z455⟩,⟨(R u91 Z1440 91),Z6580,(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u113 Z2602 113),Z4146⟩,⟨⟨(R Z612 u80 80),(R (R Z5708 u100 100) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7068 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u91 Z3045 91),Z4529⟩,⟨⟨Z985,Z6092,Z985,Z985⟩,⟨Z2160,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2160,Z2160⟩,Z3489,(R (R Z4829 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4924,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z6156,Z1019,Z1019⟩,⟨Z2242,(R Z7631 u64 64),Z2242,Z2242⟩,Z3613⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z5160 u102 102) u112 112),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1307,Z6410,Z1307,Z1307⟩,(R (R Z2458 u16 16) u64 64),Z3874⟩,⟨⟨(R Z507 u106 106),Z5432,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1489 93),(R Z6672 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2734,(R Z4235 u112 112)⟩,⟨⟨(R Z748 u16 16),Z5964,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u62 (R Z3183 u61 61) 62),(R Z4737 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4974 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z6218,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u60 Z2261 60),Z3654⟩,⟨⟨(R Z294 u72 72),(R Z5217 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1356,Z6498,Z1356,Z1356⟩,(R u113 Z2521 113),(R Z3998 u72 72)⟩,⟨⟨Z547,Z5510,Z547,Z547⟩,⟨(R u29 Z1505 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u120 Z2871 120),(R Z4333 u102 102)⟩,⟨⟨Z904,Z6008,Z904,Z904⟩,⟨Z1833,(R (R Z7434 u16 16) u80 80),Z1833,Z1833⟩,Z3337,(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5062,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1152 24),(R (R Z6298 u16 16) u80 80),(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u109 Z2319 109),Z3760⟩,⟨⟨(R u103 Z344 103),(R (R Z5272 u100 100) u112 112),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1410 91),Z6548,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u113 Z2556 113),(R Z4096 u106 106)⟩,⟨⟨Z581,(R Z5572 u112 112),Z581,Z581⟩,⟨(R u29 Z1567 29),(R Z6855 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u62 (R u60 Z2959 60) 62),(R Z4430 u100 100)⟩,⟨⟨Z936,Z6058,Z936,Z936⟩,⟨(R u103 Z2022 103),(R (R Z7458 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3427,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5109,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1206 24),(R (R Z6340 u16 16) u80 80),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u45 Z2336 45),Z3813⟩,⟨⟨Z471,(R Z5342 u100 100),Z471,Z471⟩,⟨(R u91 Z1445 91),Z6588,(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u113 Z2612 113),(R Z4161 u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5718 u102 102) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7078 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u60 Z3056 60),(R Z4536 u112 112)⟩,⟨⟨(R u24 Z994 24),Z6106,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2197,(R (R Z7484 u16 16) u80 80),Z2197,Z2197⟩,Z3496,(R (R Z4850 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,Z6178,Z1029,Z1029⟩,⟨(R u60 Z2248 60),Z7748,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3619⟩,⟨⟨(R u65 Z221 65),Z5194,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z6424,Z1321,Z1321⟩,(R u49 Z2505 49),Z3878⟩,⟨⟨Z512,(R Z5438 u112 112),Z512,Z512⟩,⟨(R u93 Z1493 93),Z6692,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u120 Z2764 120),Z4262⟩,⟨⟨(R Z774 u80 80),Z5974,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1789,(R (R Z7405 u16 16) u80 80),Z1789,Z1789⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4744 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4986 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1108 24),(R Z6232 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R (R (R Z2292 u100 100) u106 106) u124 124),Z3708⟩,⟨⟨(R Z298 u102 102),(R Z5228 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1388 91),Z6512,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u49 Z2526 49),(R (R Z4023 u72 72) u106 106)⟩,⟨⟨(R u91 Z554 91),(R Z5516 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6790 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u120 (R u104 Z2878 104) 120),(R Z4350 u112 112)⟩,⟨⟨Z908,Z6016,Z908,Z908⟩,⟨(R Z1843 u40 40),(R (R Z7439 u16 16) u80 80),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z3353,(R (R Z4777 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5068 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z6312 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2323 109),Z3764⟩,⟨⟨Z354,Z5313,Z354,Z354⟩,⟨Z1424,Z6556,Z1424,Z1424⟩,(R u49 Z2576 49),Z4123⟩,⟨⟨Z593,(R Z5603 u112 112),Z593,Z593⟩,⟨(R u93 Z1581 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2994 u124 124) u126 126),(R Z4444 u106 106)⟩,⟨⟨(R Z960 u27 27),Z6066,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2146,(R (R Z7470 u16 16) u80 80),Z2146,Z2146⟩,Z3454,(R (R Z4808 u72 72) u112 112)⟩⟩,⟨⟨⟨Z159,(R Z5120 u106 106),Z159,Z159⟩,⟨(R u24 Z1213 24),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),Z3820⟩,⟨⟨Z476,(R Z5368 u112 112),Z476,Z476⟩,⟨Z1453,Z6630,Z1453,Z1453⟩,(R u113 Z2616 113),Z4166⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5733 u106 106) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7191 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 Z3066 60),(R Z4568 u100 100)⟩,⟨⟨Z999,Z6118,Z999,Z999⟩,⟨Z2210,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2210,Z2210⟩,Z3505,(R (R (R Z4861 u72 72) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4953,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),Z6194,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2253,(R Z7822 u64 64),Z2253,Z2253⟩,Z3635⟩,⟨⟨Z261,(R Z5203 u112 112),Z261,Z261⟩,⟨Z1330,Z6432,Z1330,Z1330⟩,(R u113 Z2510 113),Z3882⟩,⟨⟨(R Z536 u27 27),(R Z5459 u112 112),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1497 93),(R Z6708 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u63 Z2805 63),(R Z4278 u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5986,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1815 u100 100),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3318,(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5016 u100 100) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z6256,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2302 45),Z3722⟩,⟨⟨Z305,(R Z5237 u100 100),Z305,Z305⟩,⟨(R u91 Z1393 91),Z6524,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u49 Z2530 49),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u91 Z558 91),Z5536,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1529 93),(R Z6805 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2893,(R Z4384 u100 100)⟩,⟨⟨Z926,Z6030,Z926,Z926⟩,⟨Z1934,(R (R Z7444 u16 16) u80 80),Z1934,Z1934⟩,Z3375,(R Z4785 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5089,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R (R Z6324 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2328 109),Z3773⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5320 u106 106),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u60 Z1429 60),(R Z6566 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2587 49),Z4132⟩,⟨⟨Z605,(R Z5619 u102 102),Z605,Z605⟩,⟨(R u93 Z1593 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4517 u102 102)⟩,⟨⟨(R u91 Z970 91),Z6082,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2156,(R (R Z7474 u16 16) u80 80),Z2156,Z2156⟩,Z3462,(R (R Z4819 u72 72) u106 106)⟩⟩,⟨⟨⟨Z166,(R Z5139 u102 102),Z166,Z166⟩,⟨(R (R u24 Z1224 24) u56 56),Z6362,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R u63 (R u45 Z2394 45) 63),Z3825⟩,⟨⟨Z486,(R Z5384 u102 102),Z486,Z486⟩,⟨(R u29 Z1473 29),Z6644,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u60 Z2648 60),(R Z4171 u112 112)⟩,⟨⟨Z696,(R (R (R Z5769 u100 100) u106 106) u112 112),Z696,Z696⟩,⟨Z1712,(R (R Z7197 u16 16) u80 80),Z1712,Z1712⟩,(R (R u60 Z3075 60) u64 64),(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z1004,Z6132,Z1004,Z1004⟩,⟨Z2224,Z7498,Z2224,Z2224⟩,Z3547,(R (R (R Z4871 u72 72) u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4916 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,Z6148,Z1009,Z1009⟩,⟨Z2239,(R Z7565 u64 64),Z2239,Z2239⟩,Z3591⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z5152 u100 100) u112 112),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u93 Z1287 93),Z6386,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3866⟩,⟨⟨Z499,(R Z5422 u102 102),Z499,Z499⟩,⟨(R u93 Z1486 93),Z6660,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2694 49),Z4212⟩,⟨⟨Z722,Z5956,Z722,Z722⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z7298 u16 16) u80 80),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4970 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z6210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u60 Z2258 60),Z3647⟩,⟨⟨Z270,(R Z5213 u102 102),Z270,Z270⟩,⟨Z1353,(R Z6448 u64 64),Z1353,Z1353⟩,(R u113 Z2517 113),(R Z3990 u72 72)⟩,⟨⟨(R u91 Z544 91),(R Z5475 u102 102),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1502 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u120 Z2867 120),Z4319⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5996,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,(R (R Z7420 u16 16) u80 80),Z1827,Z1827⟩,Z3328,(R (R Z4763 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5042 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z6284,Z1148,Z1148⟩,(R u109 Z2316 109),Z3756⟩,⟨⟨(R u103 Z341 103),(R Z5261 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u91 Z1407 91),Z6542,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u113 Z2552 113),(R Z4084 u100 100)⟩,⟨⟨Z573,(R (R Z5554 u102 102) u112 112),Z573,Z573⟩,⟨(R u29 Z1555 29),(R Z6847 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2942,(R Z4402 u112 112)⟩,⟨⟨Z932,(R (R Z6044 u16 16) u80 80),Z932,Z932⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3417,(R (R Z4794 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5097 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1202 24),(R (R Z6334 u16 16) u80 80),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u45 Z2333 45),Z3800⟩,⟨⟨Z459,(R Z5330 u100 100),Z459,Z459⟩,⟨(R u91 Z1441 91),Z6582,(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u113 Z2603 113),(R Z4150 u100 100)⟩,⟨⟨(R Z613 u80 80),(R (R Z5710 u100 100) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z7069 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z3046 u124 124) u127 127),Z4532⟩,⟨⟨Z989,Z6094,Z989,Z989⟩,⟨Z2161,(R (R Z7480 u16 16) u80 80),Z2161,Z2161⟩,Z3491,(R (R Z4831 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4926,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z6160,Z1023,Z1023⟩,⟨Z2243,Z7734,Z2243,Z2243⟩,Z3614⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z5173 u106 106) u112 112),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1309,Z6412,Z1309,Z1309⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3875⟩,⟨⟨(R Z508 u106 106),(R Z5434 u102 102),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1490 93),Z6674,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u62 Z2743 62),Z4254⟩,⟨⟨(R Z771 u80 80),Z5968,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z7398 u16 16) u80 80),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u63 Z3229 63),(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z6220,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u60 Z2262 60),Z3656⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5222,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1357,Z6500,Z1357,Z1357⟩,(R u49 Z2523 49),(R Z4000 u72 72)⟩,⟨⟨(R u91 Z548 91),(R Z5512 u102 102),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1506 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u120 (R u104 Z2872 104) 120),(R Z4334 u102 102)⟩,⟨⟨Z905,Z6010,Z905,Z905⟩,⟨Z1834,(R (R Z7435 u16 16) u80 80),Z1834,Z1834⟩,Z3339,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5064 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1154 24),(R (R Z6300 u16 16) u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2320 109),Z3761⟩,⟨⟨(R u103 Z345 103),(R (R Z5278 u102 102) u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1411 91),Z6550,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u113 Z2557 113),(R Z4103 u112 112)⟩,⟨⟨Z585,(R Z5599 u102 102),Z585,Z585⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6863,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u60 Z2962 60),(R Z4434 u102 102)⟩,⟨⟨(R Z957 u27 27),Z6060,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u103 Z2029 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3434,(R (R Z4804 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5110 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1207 24),(R (R Z6342 u16 16) u80 80),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u62 (R u45 Z2337 45) 62),Z3816⟩,⟨⟨Z472,Z5346,Z472,Z472⟩,⟨(R u91 Z1447 91),Z6592,(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u113 Z2613 113),(R Z4162 u106 106)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5719 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7079 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 Z3060 60),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨(R u24 Z995 24),(R (R Z6110 u16 16) u80 80),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2198,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3498,(R (R Z4852 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4932 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z6182,Z1030,Z1030⟩,⟨Z2249,(R Z7753 u64 64),Z2249,Z2249⟩,Z3620⟩,⟨⟨(R u65 Z232 65),Z5195,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,Z6426,Z1322,Z1322⟩,(R u113 Z2506 113),Z3879⟩,⟨⟨Z513,(R Z5455 u102 102),Z513,Z513⟩,⟨(R u93 Z1494 93),Z6696,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u120 Z2773 120),Z4264⟩,⟨⟨Z776,Z5976,Z776,Z776⟩,⟨(R Z1791 u39 39),(R (R Z7406 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u63 (R Z3237 u61 61) 63),(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5003 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1111 24),Z6238,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z3710⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z5229,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u91 Z1389 91),Z6516,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u49 Z2527 49),(R Z4025 u72 72)⟩,⟨⟨(R u91 Z555 91),(R Z5532 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6791 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u120 (R u104 Z2880 104) 120),(R Z4352 u112 112)⟩,⟨⟨Z920,Z6020,Z920,Z920⟩,⟨(R Z1844 u40 40),(R (R Z7441 u16 16) u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3357,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5078 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1186,(R (R Z6314 u16 16) u80 80),Z1186,Z1186⟩,(R u109 Z2324 109),Z3765⟩,⟨⟨(R u24 Z356 24),Z5316,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1425,Z6560,Z1425,Z1425⟩,(R u49 Z2578 49),Z4124⟩,⟨⟨Z599,(R (R Z5610 u100 100) u106 106),Z599,Z599⟩,⟨(R u93 Z1582 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4450 u112 112)⟩,⟨⟨(R Z962 u27 27),Z6074,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z2150,(R (R Z7471 u16 16) u80 80),Z2150,Z2150⟩,Z3456,(R Z4813 u72 72)⟩⟩,⟨⟨⟨Z162,Z5121,Z162,Z162⟩,⟨(R u24 Z1215 24),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u45 Z2383 45),Z3821⟩,⟨⟨Z478,(R (R Z5375 u100 100) u106 106),Z478,Z478⟩,⟨Z1456,Z6632,Z1456,Z1456⟩,(R u113 Z2617 113),Z4167⟩,⟨⟨Z671,(R Z5738 u112 112),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7192 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z3067 60),(R (R Z4572 u100 100) u112 112)⟩,⟨⟨(R u24 Z1000 24),Z6120,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2217,Z7490,Z2217,Z2217⟩,Z3506,(R (R (R Z4863 u72 72) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4955,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),Z6196,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u60 Z2254 60),(R Z7826 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3637⟩,⟨⟨Z262,Z5208,Z262,Z262⟩,⟨Z1333,Z6434,Z1333,Z1333⟩,(R u113 Z2512 113),Z3885⟩,⟨⟨Z539,(R (R Z5464 u100 100) u102 102),Z539,Z539⟩,⟨(R u93 Z1498 93),(R Z6712 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2810 u39 39) u56 56),(R Z4296 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5988,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1820,(R (R Z7412 u16 16) u80 80),Z1820,Z1820⟩,Z3319,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5022 u102 102) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),Z6258,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2303 45),Z3733⟩,⟨⟨Z308,(R Z5238 u102 102),Z308,Z308⟩,⟨(R u91 Z1394 91),Z6528,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u49 Z2531 49),Z4050⟩,⟨⟨Z560,(R Z5537 u112 112),Z560,Z560⟩,⟨(R u93 Z1531 93),Z6815,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2895 49),(R Z4385 u102 102)⟩,⟨⟨Z927,Z6034,Z927,Z927⟩,⟨Z1943,(R (R Z7446 u16 16) u80 80),Z1943,Z1943⟩,Z3384,(R Z4788 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5091,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R (R Z6326 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2329,Z3774⟩,⟨⟨(R u1 Z408 1),Z5321,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1431 60),(R Z6568 u64 64),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2588 49),Z4134⟩,⟨⟨Z606,(R Z5632 u106 106),Z606,Z606⟩,⟨Z1606,(R (R Z6943 u16 16) u80 80),Z1606,Z1606⟩,Z2999,(R Z4518 u102 102)⟩,⟨⟨(R u91 Z971 91),Z6084,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2157,(R (R Z7475 u16 16) u80 80),Z2157,Z2157⟩,Z3465,(R Z4820 u72 72)⟩⟩,⟨⟨⟨Z167,(R Z5141 u106 106),Z167,Z167⟩,⟨Z1254,Z6366,Z1254,Z1254⟩,(R u45 Z2395 45),Z3830⟩,⟨⟨Z488,(R (R Z5385 u102 102) u112 112),Z488,Z488⟩,⟨(R u29 Z1475 29),Z6648,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R Z2651 u56 56),(R Z4172 u112 112)⟩,⟨⟨Z714,(R (R (R Z5797 u102 102) u106 106) u112 112),Z714,Z714⟩,⟨Z1723,(R (R Z7199 u16 16) u80 80),Z1723,Z1723⟩,(R (R u60 Z3078 60) u64 64),(R (R Z4602 u102 102) u112 112)⟩,⟨⟨Z1005,Z6134,Z1005,Z1005⟩,⟨Z2225,(R Z7500 u64 64),Z2225,Z2225⟩,Z3550,(R (R Z4883 u72 72) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19823 ok19823)
