import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s37531 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3342691) (lf 81369229475860) (lf 548869)) (node (lf 15772016811) (lf 900812289282998302) (lf 15772016811) (lf 15772016811)) (node (lf 7583965261) (lf 7822284277342989189172) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 1107975678689460260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739467) (lf 138546787147806) (lf 90163175014436) (lf 1006739467)) (node (lf 7852171301) (lf 1135023662652096542) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002144061571222) (lf 7896125303430559924288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415221) (lf 138004547862608) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626131) (lf 1144024264971190339) (lf 17180524592) (lf 99516339626131)) (node (lf 4094074925) (lf 9298167911833444024360) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 10402881584) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 1153003977105915912) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 417827) (lf 6715398554930970476572) (lf 417827) (lf 417827)) (node (lf 117661167575174) (lf 131952938975276) (lf 117661167575174) (lf 117661167575174)) (node (lf 16577847527) (lf 1062934733740933134) (lf 16577847527) (lf 16577847527)) (node (lf 3457325) (lf 8707836057283482812428) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3342709) (lf 140747421122580) (lf 872488965)) (node (lf 846771849111306380) (lf 11543085086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309182611) (lf 7896161325630509187124) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 130852286480422) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988683) (lf 11544059948) (lf 8707755005684329529380) (lf 11610988683)) (node (lf 3691307031) (lf 1144052852273938462) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509769) (lf 138551351017536) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041811574325428) (lf 1130534362850115672) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5838725143) (lf 1144031961552699459) (lf 1071965570347958342) (lf 5838725143)) (node (lf 9298023808193998979228) (lf 6715425585324827770924) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827427) (lf 1130522262853320712) (lf 827427) (lf 827427)) (node (lf 1157564758318907584) (lf 74772159791112) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 125906229502117) (lf 8855247889082935050268) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532530700077023240) (lf 7527091332868290822190) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 128108608430249) (lf 85222083919892) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506497) (lf 1153003977508569102) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1351813) (lf 3359103) (lf 891795194289373206) (lf 1351813)) (node (lf 131404458745999) (lf 900818886352863262) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510599237781) (lf 138550545711156) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 129752774836272) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 25840603750411) (lf 1008905279020367907) (lf 108856349163558) (lf 25840603750411)) (node (lf 532535) (lf 95668786282536) (lf 532535) (lf 532535)) (node (lf 1827019) (lf 123158993305676) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365782) (lf 1108015258624950299) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 729111) (lf 918820090991067164) (lf 1062968266563715152) (lf 729111)) (node (lf 17114325167) (lf 9297978762848117375020) (lf 17114325167) (lf 17114325167)) (node (lf 1089999768121016482) (lf 738675560435449868) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3227913) (lf 140746615816200) (lf 3227913) (lf 3227913))) (node (node (lf 2751782949) (lf 109961632350236) (lf 2751782949) (lf 2751782949)) (node (lf 15772246155) (lf 8855337970971087274030) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1130512368188047382) (lf 16040943787) (lf 16040943787)) (node (lf 3244369) (lf 140747018125326) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 1080949679992627228) (lf 1071939182068891670) (lf 13355835527)) (node (lf 11216124835161333678120) (lf 954868679756480542) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 103367511405016791359471638) (lf 9298113876334496874550) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507124990184) (lf 1062958374113345606) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10134659219) (lf 1135007169977540662) (lf 1071975465952673830) (lf 10134659219)) (node (lf 2056381) (lf 9371846801737359360040) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 9372081013107238862932) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653533) (lf 7969633025762309292040) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537312397) (lf 8855193845887406506012) (lf 9076843038133824847960) (lf 10537312397)) (node (lf 14295867525) (lf 8855355984270085161004) (lf 14295867525) (lf 14295867525)) (node (lf 16443547813) (lf 140754333827084) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 738667310071709708) (lf 3408159) (lf 3408159))) (node (node (lf 7046832169) (lf 9298122869240100470812) (lf 7046832169) (lf 7046832169)) (node (lf 5436432455) (lf 9371954891426951331886) (lf 5436432455) (lf 5436432455)) (node (lf 139104396091627) (lf 137999715450916) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440987) (lf 8560262105793049591822) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 140747420860436) (lf 1106053)) (node (lf 24741897609229) (lf 11274616862) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 105565196386356) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 10402267174) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 810740302842593320) (lf 1044925280483065892) (lf 13624270987)) (node (lf 134702322573477) (lf 14362001438) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 8855392024062220468288) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 138005084799056) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670533) (lf 13690830915) (lf 1108004263508508720) (lf 117108525670533)) (node (lf 8389107757) (lf 9372026945722454507560) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818520) (lf 698140414741495816) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304359002353) (lf 7969732104954111623176) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1351717) (lf 7895990175650529263644) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 139649520484396) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1130538755930636302) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 6051198666989325418510) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3277175) (lf 8707908119275567382548) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 819750793317302302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 9371900851529957670964) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 138005219033126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537246853) (lf 900815593925050414) (lf 1044925280483409956) (lf 10537246853)) (node (lf 65424633159703) (lf 7527046293573482151976) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687688) (lf 116561655005256) (lf 123159866687688) (lf 123159866687688)) (node (lf 65428660084791) (lf 140751984877656) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118209782145159) (lf 1144046255204073539) (lf 8560262136579375169606) (lf 118209782145159)) (node (lf 8523358271) (lf 7896017206044386557996) (lf 8523358271) (lf 8523358271)) (node (lf 548899) (lf 1130533257969762312) (lf 548899) (lf 548899)) (node (lf 3195139) (lf 140746615554056) (lf 3195139) (lf 3195139))) (node (node (lf 8412490009117514285188) (lf 7084369465202851627036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906183) (lf 100067235512366) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 1062934734143586324) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211591) (lf 738668409583337486) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 82468741185558) (lf 2617319431)) (node (lf 1071961176664260750) (lf 1008905279020367902) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482325) (lf 7896071254737473241142) (lf 16443482325) (lf 16443482325)) (node (lf 62129722695761) (lf 134150821412912) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9961448981879698046982) (lf 12080144436) (lf 130849266073638) (lf 9961448981879698046982)) (node (lf 532521) (lf 8264952085320225423400) (lf 532521) (lf 532521)) (node (lf 2056403) (lf 9298239989218691383372) (lf 2056403) (lf 2056403)) (node (lf 1144050110474928310) (lf 1130538762373087342) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 729097) (lf 1080949679992324124) (lf 140751984590928) (lf 729097)) (node (lf 17248559293) (lf 8265006130714777223212) (lf 17248559293) (lf 17248559293)) (node (lf 7047258149) (lf 137998104920076) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 1153040260990173192) (lf 3195149) (lf 3195149))) (node (node (lf 26940786663433) (lf 8855355975473992138780) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 112161863598126) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 1130522263792844822) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342675) (lf 1071934784022118414) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4899020807) (lf 1144000075715338268) (lf 8707836062781040951318) (lf 4899020807)) (node (lf 92487031301390908245950482) (lf 1135012667535654942) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122610110881991) (lf 117659958689846) (lf 122610110881991) (lf 122610110881991)) (node (lf 1990771) (lf 1098987171132375110) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 12886237248) (lf 140753461166118) (lf 14161207443)) (node (lf 2056383) (lf 9371864816135868874792) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 9372026971011221946454) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513899808129212) (lf 5534689829625983565832) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777399830) (lf 6641602571436743295004) (lf 1153051261475323992) (lf 10551960982613777399830)) (node (lf 125358017413252) (lf 7896161321232462676012) (lf 125358017413252) (lf 125358017413252)) (node (lf 7986815079) (lf 85221680922638) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 891789696731316236) (lf 3522847) (lf 3522847))) (node (node (lf 11342741640) (lf 9371954881531346681884) (lf 11342741640) (lf 11342741640)) (node (lf 7449747471) (lf 138550143057966) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639725) (lf 1130512369127571492) (lf 139104127639725) (lf 139104127639725)) (node (lf 3318163) (lf 1153040261392826382) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 9002902902068126203924) (lf 1138823)) (node (lf 59926672416781) (lf 810742494416699422) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 109963242962996) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 10402529318) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 24740957888523) (lf 783720904101576748) (lf 90165322580004) (lf 24740957888523)) (node (lf 134702322458773) (lf 15033171998) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 8855401031261475225664) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 17180876880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954848892909928580) (lf 1080980466318344259) (lf 140753058463792) (lf 954848892909928580)) (node (lf 12953559197) (lf 6641611587432091074604) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 137997836402696) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 74770012225544) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88255274414891845003001860) (lf 9297942725255005323292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745223) (lf 7896017207143898185774) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 738675560972320788) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326259) (lf 9002677718788222386190) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 9076861015148939018260) (lf 10000343173)) (node (lf 61026184060967) (lf 963865983540641822) (lf 61026184060967) (lf 61026184060967)) (node (lf 1531287650685304852) (lf 9371909858729212428340) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9372026984762366017710) (lf 138001997414448) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758603405) (lf 11678277678) (lf 1107975676206120996) (lf 13758603405)) (node (lf 135252682399922) (lf 94569274638376) (lf 135252682399922) (lf 135252682399922)) (node (lf 680011) (lf 131954818023496) (lf 680011) (lf 680011)) (node (lf 13798700558169410289718) (lf 1071984265065775208) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870385950048390) (lf 17046683715) (lf 8781695123058330501190) (lf 963870385950048390)) (node (lf 4228243487) (lf 9297969755648862617644) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 1130537656016338952) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 8707754990291166740488) (lf 3416479) (lf 3416479))) (node (node (lf 30239724199943) (lf 8264961085922410414108) (lf 30239724199943) (lf 30239724199943)) (node (lf 14564270217) (lf 7822284274044454305838) (lf 14564270217) (lf 14564270217)) (node (lf 1049465172316979368) (lf 1130538756333289492) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375433) (lf 8781388847497343172622) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4764852231) (lf 774708756574732316) (lf 1107967979624464406) (lf 4764852231)) (node (lf 62125695688749) (lf 1144013269854748702) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 9298023804341949300790) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992464) (lf 17181138992) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9597722761) (lf 864791188308672547) (lf 972886377069330470) (lf 9597722761)) (node (lf 516139) (lf 100066832859176) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 117661971955796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 140753864188020) (lf 2072827) (lf 2072827))) (node (node (lf 253979) (lf 6346436651858344083484) (lf 1071986461069115472) (lf 253979)) (node (lf 680003) (lf 9371810775139363586092) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 972862741059141644) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 9003074032256896827400) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241161) (lf 7896161312436369653788) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495254455284244492) (lf 9371900848231422787630) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 68727060930605) (lf 1071941933532561430) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539285) (lf 7969885230639977381902) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11342520455) (lf 98960543219742) (lf 8781695096670051434518) (lf 11342520455)) (node (lf 12282388627) (lf 1008918473160097822) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 9298167919530025418806) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 140750777180230) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329107) (lf 918844280247222339) (lf 1062958370958917680) (lf 1946329107)) (node (lf 1400987) (lf 9298113868637915480104) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 9298240000213807661152) (lf 778327) (lf 778327)) (node (lf 14093884496544902398014) (lf 7969660047360073564168) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1843357) (lf 7822194192156302082076) (lf 1153051262549065832) (lf 1843357)) (node (lf 5839069255) (lf 9371900847131911159852) (lf 5839069255) (lf 5839069255)) (node (lf 7449927751) (lf 891797947900542990) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 140746883989516) (lf 3309861) (lf 3309861))) (node (node (lf 15570641032) (lf 138548935098396) (lf 15570641032) (lf 15570641032)) (node (lf 12322920488879407054918) (lf 7896026217641687826484) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 132507057823917) (lf 1130522264732368932) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473761) (lf 675621313334919188) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 1062930883168305172) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 954857684640038942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309199059) (lf 8265060178308352278580) (lf 16309199059) (lf 16309199059)) (node (lf 7449960495) (lf 127553751547942) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887797112474035109892) (lf 954857689941966892) (lf 140748494602276) (lf 9887797112474035109892)) (node (lf 1098977826827436180) (lf 1135039055815114782) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 123158187999296) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980596) (lf 1062968269717995608) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1144030862041055299) (lf 140753461166128) (lf 1237015)) (node (lf 16980091061) (lf 7895990184446622285868) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 1130512367248523272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224555201) (lf 1062924286098194440) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517145063557) (lf 7379508363183486566428) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852041) (lf 9297969756748374245422) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960348811304) (lf 85222083657748) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3350935) (lf 7305586271203111387150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 738672807629848598) (lf 11074117765)) (node (lf 34637770711055) (lf 1135002771930857502) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311307530389) (lf 9371954894725486215220) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144045712696983726) (lf 118755510911024) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835717) (lf 900818892459933748) (lf 1153040262869221412) (lf 112711552835717)) (node (lf 1107989974220161174) (lf 7084333443002902364200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810635) (lf 8265096220299510841420) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 1108013062084804712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 188437) (lf 783712100156686364) (lf 1153051260267364422) (lf 188437)) (node (lf 12953575599) (lf 7896026213243641315372) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 140754333794312) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 1044909887320621064) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120682653817520134) (lf 7527136358968959959068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 105564793733166) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 137998775926806) (lf 16040960235) (lf 16040960235)) (node (lf 3490125) (lf 78068547108878) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 900805692213452828) (lf 8560181045397803286550) (lf 9597689991)) (node (lf 62125695672361) (lf 1080963973643681822) (lf 62125695672361) (lf 62125695672361)) (node (lf 65426781003847) (lf 8265060179407863906358) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419363565) (lf 972886381565771846) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9530605704) (lf 963870381587324982) (lf 127550328799270) (lf 9530605704)) (node (lf 1564861) (lf 9371810772940340330536) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 131955623329876) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 8707493781512778776584) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 7084306414808068325404) (lf 140753863868496) (lf 1286173)) (node (lf 15369674953) (lf 8855337969871575646252) (lf 15369674953) (lf 15369674953)) (node (lf 16443613413) (lf 1071941932861472780) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1153055654153191432) (lf 3473693) (lf 3473693))) (node (node (lf 2751766537) (lf 9298113862040845713436) (lf 2751766537) (lf 2751766537)) (node (lf 15906611405) (lf 9371909855430677545006) (lf 15906611405) (lf 15906611405)) (node (lf 59930162339885) (lf 1130538756467507222) (lf 59930162339885) (lf 59930162339885)) (node (lf 3473751) (lf 972855590743834638) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13490004101) (lf 131948912074782) (lf 1153051257046138902) (lf 13490004101)) (node (lf 1482805) (lf 1144026463994478622) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 138550679928886) (lf 122609976533143) (lf 122609976533143)) (node (lf 16309182643) (lf 138003205521488) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704491029) (lf 1080973869248479299) (lf 118753162035248) (lf 5704491029)) (node (lf 4362575925) (lf 9298122875837170237480) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 9372081019704308629600) (lf 778271) (lf 778271)) (node (lf 141304358887647) (lf 7305586267904576503816) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1335331) (lf 94568469331996) (lf 9076897092324469669996) (lf 1335331)) (node (lf 127008023060679) (lf 8855446056262632734764) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 972862741193359374) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 972854491232206860) (lf 3260711) (lf 3260711))) (node (node (lf 11745468587) (lf 783718697226534942) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879407022094) (lf 9297978767246163886132) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139104127590605) (lf 1071946881670430756) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162467) (lf 738671705970737172) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 81369229557780) (lf 90119)) (node (lf 15771984011) (lf 918826688060915742) (lf 15771984011) (lf 15771984011)) (node (lf 6510223433) (lf 7896071253637961613364) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167084) (lf 1130538757407031332) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033271307) (lf 139646432993310) (lf 891802890870767652) (lf 5033271307)) (node (lf 7852171285) (lf 1144030862041055262) (lf 7852171285) (lf 7852171285)) (node (lf 9076770979996205891734) (lf 8855355995265201438784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329300533) (lf 130852286480464) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117108525670547) (lf 954875276826345539) (lf 1044953867785797680) (lf 117108525670547)) (node (lf 4094074909) (lf 9371954888128416448552) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 698134917183275016) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 738665108229881864) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351843) (lf 7084333436405832597532) (lf 1351843) (lf 1351843)) (node (lf 126457260597382) (lf 9298239971626505338924) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040911047) (lf 1071941932995690510) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 8707908114877520871436) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3162487) (lf 8781623037976501747732) (lf 1409359877)) (node (lf 1062952877763674276) (lf 1135001672419213342) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1089988771796639890) (lf 8265096207105371308084) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192090799) (lf 138004682096678) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758472331) (lf 1144008871808360492) (lf 8781541981979301953572) (lf 13758472331)) (node (lf 7986405415) (lf 6420241649148895789096) (lf 7986405415) (lf 7986405415)) (node (lf 123709622493385) (lf 139650862661696) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 1130538760896692312) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 15033172035) (lf 1098987168514834502) (lf 5838921751)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1044920334828765192) (lf 843843) (lf 843843)) (node (lf 1157563658807279808) (lf 972852292208689160) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 125906229436549) (lf 98966515908636) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564270279) (lf 7896026214343152943150) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 137998642053140) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522881) (lf 738668406764765198) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3383707) (lf 82468741103638) (lf 1105927)) (node (lf 104465350082702) (lf 918833285130780702) (lf 104465350082702) (lf 104465350082702)) (node (lf 16443449557) (lf 139650057355316) (lf 16443449557) (lf 16443449557)) (node (lf 62129856913489) (lf 138004547862576) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080497675) (lf 1008905283517022260) (lf 5369102374) (lf 2080497675)) (node (lf 450601) (lf 9371729708147047514152) (lf 450601) (lf 450601)) (node (lf 2056415) (lf 9298167931624653324364) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365750) (lf 1108015258960576620) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 172041) (lf 954848888546902044) (lf 1071975465952673872) (lf 172041)) (node (lf 1581121) (lf 9371765739143089799212) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 85221546704908) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 8560262102494514708488) (lf 3293449) (lf 3293449))) (node (node (lf 22542605918217) (lf 9371846795140289593372) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656552321162) (lf 109962840309806) (lf 128656552321162) (lf 128656552321162)) (node (lf 15772246187) (lf 85222218137622) (lf 15772246187) (lf 15772246187)) (node (lf 3293521) (lf 78070694674446) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 1107967979624726550) (lf 13355901063)) (node (lf 11216124835161333661736) (lf 963875879145439262) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 103367511432038939215052822) (lf 9371900852629469298742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753663541484) (lf 1130533262130511942) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013707411) (lf 1144014369366499382) (lf 1062977062656868390) (lf 12013707411)) (node (lf 1564851) (lf 8265060171711282511912) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 123159664394326) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131228) (lf 8707502788712033533960) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 92369446043676) (lf 1153049062452035672) (lf 8117414155484147122316)) (node (lf 15369609349) (lf 112161729380396) (lf 15369609349) (lf 15369609349)) (node (lf 1876133) (lf 698140415144149006) (lf 1876133) (lf 1876133)) (node (lf 3440927) (lf 7969732107153134878732) (lf 3440927) (lf 3440927))) (node (node (lf 57727649128457) (lf 9371909845535072895004) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747531) (lf 131953073193006) (lf 7449747531) (lf 7449747531)) (node (lf 132507057873101) (lf 90170355744804) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473755) (lf 8707836058382994440206) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 891794095449096212) (lf 1138821)) (node (lf 59926403964941) (lf 1134999473395925022) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192781) (lf 9298023803242437673012) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 16844718118) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624500363) (lf 900812295390167080) (lf 1062939679260983332) (lf 13624500363)) (node (lf 134702322573461) (lf 1135024762163740702) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 116561118134336) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 135250333057104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 1135019264605519939) (lf 140751984590896) (lf 117110136348821)) (node (lf 8389107741) (lf 138549740404776) (lf 8389107741) (lf 8389107741)) (node (lf 193520556818512) (lf 738675560167014408) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002337) (lf 8560027915313891016712) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 29140078370853) (lf 8264925057125391384604) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 9372080991117006307372) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454227529) (lf 140747891392526) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244337) (lf 666610815545278478) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3342711) (lf 9003056024455457079316) (lf 2483200005)) (node (lf 1062952877763625100) (lf 864786790262095902) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1531287650886656082) (lf 8265105214304626065460) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 140203773485231) (lf 17181138982) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988677) (lf 900815587818102830) (lf 1062939679261327396) (lf 11610988677)) (node (lf 135801968418967) (lf 7895981175048344272936) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866671304) (lf 8855401035659521736776) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826975162455) (lf 140754334449752) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100065692762246) (lf 16912769148) (lf 8707836089169320017990) (lf 100065692762246)) (node (lf 4228309039) (lf 8264952087519248678956) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1071941932593037320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 891787498379329544) (lf 3219847) (lf 3219847))) (node (node (lf 8412526037914533249156) (lf 7379517370382741323804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125705) (lf 9297978763947629002798) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 1130533258775068692) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227975) (lf 7969732108252646506510) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 98966985793588) (lf 972859988790083606) (lf 4764803079)) (node (lf 130854635823246) (lf 1080962874132037662) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832803989) (lf 8265006136212335362102) (lf 14832803989) (lf 14832803989)) (node (lf 62129722695729) (lf 138005084799024) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222795) (lf 1135006073083625524) (lf 134148203610150) (lf 11745222795)) (node (lf 516157) (lf 98967321215016) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 138552156323916) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 140753461534830) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1261056275651919880) (lf 10469228572) (lf 1062977062656868432) (lf 1261056275651919880)) (node (lf 140750441922748) (lf 8855301941074556616748) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 891797947766325260) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 8707908112678497615880) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128487) (lf 112160655638556) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495254455284244554) (lf 9298077843139431333934) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 68726792478765) (lf 1044920335768289302) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375445) (lf 1107963581577953294) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4899020805) (lf 94562496643102) (lf 8781623039076013375510) (lf 4899020805)) (node (lf 12282405043) (lf 1144019866924613662) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 9298122883533751631926) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913395) (lf 1130537660177088582) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 12885450816) (lf 108857020432432) (lf 14161436819)) (node (lf 1466539) (lf 8265096200508301541416) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 138552827412566) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 666607514862911496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399822) (lf 6715389547731715719196) (lf 1153052360986968152) (lf 10551960982613777399822)) (node (lf 125358554284164) (lf 8265096202707324796972) (lf 125358554284164) (lf 125358554284164)) (node (lf 7047274567) (lf 137998239055886) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 76971183046668) (lf 3178789) (lf 3178789))) (node (node (lf 15570641060) (lf 131951865233436) (lf 15570641060) (lf 15570641060)) (node (lf 5033746447) (lf 139649654702126) (lf 5033746447) (lf 5033746447)) (node (lf 130307900154029) (lf 90170356006948) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375457) (lf 1153049057485979662) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1153030366190682132) (lf 1204359)) (node (lf 33538124849165) (lf 819749693805658142) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 9298059832039456702516) (lf 5839167571) (lf 5839167571)) (node (lf 7584210991) (lf 16844980262) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143932939) (lf 810742501865848876) (lf 972867685371478052) (lf 42333143932939)) (node (lf 846776247694688404) (lf 1135030259721961502) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973401673) (lf 117660629778496) (lf 5973401673) (lf 5973401673)) (node (lf 139104664330421) (lf 17181925456) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087519248530) (lf 14227767331) (lf 1071986461069115440) (lf 954862087519248530)) (node (lf 16980123837) (lf 6715398563727063498796) (lf 16980123837) (lf 16980123837)) (node (lf 15101305049) (lf 85221278351368) (lf 15101305049) (lf 15101305049)) (node (lf 141304358772929) (lf 74772159709192) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 99517413531813) (lf 9371729701549977747484) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 8264952088618760306734) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040680) (lf 1130493676355878932) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359035) (lf 1153002877996924942) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 1153051256911921172) (lf 11074084997)) (node (lf 61026184060943) (lf 1008901980485435422) (lf 61026184060943) (lf 61026184060943)) (node (lf 1531287650886656020) (lf 8855446060660679245876) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 1080995317913796782) (lf 10402529328) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13758734477) (lf 1144009971319988270) (lf 140748494864420) (lf 13758734477)) (node (lf 1107989974220161174) (lf 9371720700947792756776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765696389844098957338) (lf 9372026963314640552008) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 140204310421719) (lf 1130534363923857512) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117659959222406) (lf 1144052852273938499) (lf 9076843028238220197958) (lf 117659959222406)) (node (lf 8523341871) (lf 9371756731943835041836) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 1107970729612066824) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 8781541966586139164680) (lf 3449251) (lf 3449251))) (node (node (lf 88858040197222780681601030) (lf 100066027552796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012041) (lf 7896071250339426730030) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110232232) (lf 140754333892628) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375437) (lf 9002749776382260445198) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617434119) (lf 783712100156727324) (lf 140747555078166) (lf 2617434119)) (node (lf 35737416622121) (lf 864791188308672542) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426915254343) (lf 8855337975369133785142) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577312605488510795824) (lf 17181925424) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171597) (lf 864791194952532022) (lf 1044943972181000230) (lf 1171597)) (node (lf 516123) (lf 9297978760649094119464) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 9298122900026426048596) (lf 15101305045) (lf 15101305045)) (node (lf 2089211) (lf 140754334679156) (lf 2089211) (lf 2089211))) (node (node (lf 1286299) (lf 6420223628153316507676) (lf 1108015258624950352) (lf 1286299)) (node (lf 14295867593) (lf 7527172396562072010796) (lf 14295867593) (lf 14295867593)) (node (lf 16443580645) (lf 1044920335097200652) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 9076861008551869251592) (lf 3375389) (lf 3375389))) (node (node (lf 3288670245) (lf 8265096193911231774748) (lf 3288670245) (lf 3288670245)) (node (lf 15906480331) (lf 8855401021365870575662) (lf 15906480331) (lf 15906480331)) (node (lf 62129722466349) (lf 1130534358420930582) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 8560181040999756775438) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490004103) (lf 109955995164702) (lf 9076843001849941131286) (lf 13490004103)) (node (lf 16308953267) (lf 1080976068271767582) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 9371954895824997842998) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 140750776918086) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 954873077803057219) (lf 1071965570347876400) (lf 29139004465171)) (node (lf 2056363) (lf 9371900844932887904296) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 9372026976508780085344) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 8707529810309797806088) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15101075613) (lf 7895981168451274506268) (lf 1153052362060709992) (lf 15101075613)) (node (lf 6912811079) (lf 8855401020266358947884) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 1130512367651176462) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 7969885229540465754124) (lf 3162407) (lf 3162407))) (node (node (lf 127554691563656) (lf 139648446742556) (lf 127554691563656) (lf 127554691563656)) (node (lf 12322848423588385046542) (lf 8264961099116549947444) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104396091597) (lf 1044925283906158628) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490145) (lf 7969669061156398088212) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335443) (lf 3195253) (lf 1071938082557263892) (lf 1335443)) (node (lf 130303739125925) (lf 963864884028997662) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 8855355988668131672116) (lf 14295916691) (lf 14295916691)) (node (lf 8523735143) (lf 138004279394342) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797121270128132100) (lf 963864884029186092) (lf 891802891542118436) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 1144046255204073502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 131954281152576) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513849524) (lf 1062968267570511960) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2080563219) (lf 14362001443) (lf 972886377069412422) (lf 2080563219)) (node (lf 12684992669) (lf 8264925065921484406828) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 85221278613512) (lf 843877) (lf 843877)) (node (lf 1157564759124345056) (lf 1071931485487153160) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 125906229469349) (lf 7527082315773431414812) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 9371756733043346669614) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960214593576) (lf 137998641790996) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375425) (lf 675618014800035854) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155205) (lf 3473789) (lf 7969732112650693017622) (lf 1155205)) (node (lf 61026049777679) (lf 1144009971319816222) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416787) (lf 131953475846196) (lf 16443416787) (lf 16443416787)) (node (lf 1974385) (lf 138003205521456) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 918833285130903604) (lf 8707908128071660404772) (lf 112711552966797)) (node (lf 4362526773) (lf 7379481348182792060968) (lf 4362526773) (lf 4362526773)) (node (lf 2056413) (lf 116561923440716) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 1130538761970434152) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972877333) (lf 810733698323562524) (lf 1153052359779008582) (lf 5972877333)) (node (lf 17114341567) (lf 8264961094718503436332) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 698136016963354636) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 1062924286098538504) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 7896071240443822080028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 630859) (lf 9298023799943902789678) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 85222217875478) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 78070694592526) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 954852741669879836) (lf 1153030366324899862) (lf 10134560903)) (node (lf 62126769446957) (lf 12214255646) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426781003799) (lf 112162400469046) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363561) (lf 1130522267014070342) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 12214255651) (lf 130849266335782) (lf 1204243)) (node (lf 1548467) (lf 7896107275837910876200) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 9298239993616737894484) (lf 14832804045) (lf 14832804045)) (node (lf 1711436586065756220) (lf 1152998479547695112) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1279038238836817932) (lf 7822176177757792567324) (lf 140753998102608) (lf 1279038238836817932)) (node (lf 14295834757) (lf 109962706092076) (lf 14295834757) (lf 14295834757)) (node (lf 1941733) (lf 1130534357749841932) (lf 1941733) (lf 1941733)) (node (lf 3490077) (lf 1153056753664835592) (lf 3490077) (lf 3490077))) (node (node (lf 7046766629) (lf 9371900838335818137628) (lf 7046766629) (lf 7046766629)) (node (lf 14832738445) (lf 8855446057362144362542) (lf 14832738445) (lf 14832738445)) (node (lf 68726792233005) (lf 140747891458070) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539287) (lf 1044913185855504398) (lf 3539287) (lf 3539287)))) (node (node (node (lf 110512261111941) (lf 286750) (lf 1153052356557783062) (lf 110512261111941)) (node (lf 64324987412517) (lf 963886874261880862) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 139650191573046) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 127553751547984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704687637) (lf 13422362659) (lf 127550328799280) (lf 5704687637)) (node (lf 4362575917) (lf 9371909852132142661672) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 138554572243056) (lf 8523603999) (lf 8523603999)) (node (lf 141304358887615) (lf 675614716265152520) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 303139) (lf 9297933718055750565916) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 123156845821996) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 972855593092710414) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 1062926485121794060) (lf 3309863) (lf 3309863))) (node (node (lf 11611234443) (lf 810740295393411102) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879004368910) (lf 9371765743541136310324) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104127590573) (lf 1130534359360454692) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195235) (lf 7305649324896429572116) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 548875) (lf 3211625) (lf 972858889278455828) (lf 548875)) (node (lf 8633859947400709554314) (lf 954855485616750622) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965257) (lf 8265006135112823734324) (lf 7583965257) (lf 7583965257)) (node (lf 8855504637150434525356) (lf 140748495478820) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624254603) (lf 774711505823563816) (lf 90165322498084) (lf 13624254603)) (node (lf 64324987297813) (lf 1008923970718318622) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 112163071557696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329169461) (lf 138004682096720) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283283) (lf 963882476215304259) (lf 1062968266563715120) (lf 117110136283283)) (node (lf 8389107765) (lf 131952670539816) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 698136016694919176) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099197104318) (lf 738665108900970504) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1400995) (lf 7379481341585722294300) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789254) (lf 9372026947921477763116) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781959) (lf 1130534357884059662) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 1153049057351761932) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3211639) (lf 9002983966861419020308) (lf 2483101701)) (node (lf 1062944631225090188) (lf 1144008871808172062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 116560312827956) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 138005084799014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112710479093899) (lf 810743593928343587) (lf 1153030367264423972) (lf 112710479093899)) (node (lf 7986405399) (lf 6641602578033813061672) (lf 7986405399) (lf 7986405399)) (node (lf 123159866687700) (lf 9372081002112122585152) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975260759) (lf 140751984590875) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832447049751) (lf 16107044899) (lf 1107994367903793222) (lf 47832447049751)) (node (lf 4362592303) (lf 7527082324569524437036) (lf 4362592303) (lf 4362592303)) (node (lf 876611) (lf 1130531058946473992) (lf 876611) (lf 876611)) (node (lf 3162371) (lf 1044909887320358920) (lf 3162371) (lf 3162371))) (node (node (lf 6641602578041397330052) (lf 9297969746852769595420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 8264961095818015064110) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 1044920335634071572) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 738668407435853838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 140747554996246) (lf 1006706695)) (node (lf 130854635823274) (lf 954862082686615582) (lf 130854635823274) (lf 130854635823274)) (node (lf 14564368533) (lf 9372080995515052818484) (lf 14564368533) (lf 14564368533)) (node (lf 62129856913457) (lf 130852286480432) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080497671) (lf 12080021539) (lf 118753161773094) (lf 2080497671)) (node (lf 532533) (lf 7379508369780556333096) (lf 532533) (lf 532533)) (node (lf 1826971) (lf 9371954907919625748556) (lf 1826971) (lf 1826971)) (node (lf 1144050111280234678) (lf 1099009161364930670) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5972860937) (lf 963856087935860764) (lf 1098997064119550032) (lf 5972860937)) (node (lf 1441187619047702576) (lf 7527136367765052981292) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 137998104838156) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 8707836055084459556872) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241189) (lf 7896125283639350624284) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 9371846805035894243374) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 137998776270870) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342673) (lf 972855590743572494) (lf 3342673) (lf 3342673)))) (node (node (node (lf 891795199122014343) (lf 10469531676) (lf 140747555340310) (lf 891795199122014343)) (node (lf 1466419) (lf 1080969471201902622) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 8265105215404137693238) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753663541480) (lf 1071965573368102982) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 918839882200670272) (lf 140753058463782) (lf 14161191059)) (node (lf 1564843) (lf 8855355982071061905448) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 131955757547606) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 8781289765007005958152) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 34636696838159) (lf 9297915703657241051164) (lf 8781713147352444665944) (lf 34636696838159)) (node (lf 125358554317000) (lf 9298077842039919706156) (lf 125358554317000) (lf 125358554317000)) (node (lf 1892455) (lf 1130485979371716622) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 9002749775282748817420) (lf 3473695) (lf 3473695))) (node (node (lf 7046766601) (lf 8855446047466539712540) (lf 7046766601) (lf 7046766601)) (node (lf 7449747527) (lf 9298239972726016966702) (lf 7449747527) (lf 7449747527)) (node (lf 132507057873069) (lf 137999715532836) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490139) (lf 8781623034677966864398) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 7969885233938512265236) (lf 1204357)) (node (lf 26941055082509) (lf 1144006672784883742) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 9371810779537410097204) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 108862053597222) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1080956277062172707) (lf 140748494520356) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 1144031961552699422) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 9298113881832055013440) (lf 5973401685) (lf 5973401685)) (node (lf 134706483601589) (lf 138005219033168) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 1144026463994478659) (lf 1062977062656868400) (lf 117110136283269)) (node (lf 12953559221) (lf 139649252048936) (lf 12953559221) (lf 12953559221)) (node (lf 193520556769360) (lf 1130493675550572552) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304359002305) (lf 8707601867903835865096) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88253503491431971867082756) (lf 8855220867485170778140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874311) (lf 7527082325669036064814) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139051561) (lf 140754333843470) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309873) (lf 8707529813608332689422) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9592469058911473827845) (lf 3449251) (lf 1153049057888632852) (lf 9592469058911473827845)) (node (lf 1433647) (lf 918829986595848222) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 8855401024664405458996) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773452463) (lf 17181925414) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758472325) (lf 954858784151855150) (lf 1071946878650286116) (lf 13758472325)) (node (lf 135802505322647) (lf 8264916056523206393896) (lf 135802505322647) (lf 135802505322647)) (node (lf 778323) (lf 117661166649416) (lf 778323) (lf 778323)) (node (lf 69826975162423) (lf 1062977065811017832) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 117657878806662) (lf 16912449603) (lf 8781623065464292442182) (lf 117657878806662)) (node (lf 4228309023) (lf 8855247897879028072492) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 1130534357481406472) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 7969885227341442498568) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113556504708) (lf 7822239228152575868956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461608) (lf 1130534358286712852) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293511) (lf 8560027918612425900046) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 85766403506204) (lf 1044917583901753366) (lf 1543626759)) (node (lf 26941189365801) (lf 12080021534) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416725) (lf 8855301946572114755638) (lf 16443416725) (lf 16443416725)) (node (lf 62129722499121) (lf 135250333057072) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222791) (lf 1135006070465912884) (lf 17180262438) (lf 11745222791)) (node (lf 499755) (lf 7379517376979811090472) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 139651667968076) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 140754334629998) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 1134992876326076444) (lf 1071984262045827152) (lf 1269787)) (node (lf 581699) (lf 105564659515436) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130512367516958732) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 1153049057083326472) (lf 3293453) (lf 3293453))) (node (node (lf 2751782921) (lf 9298077833243826683932) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104460) (lf 9371864819434403758126) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129722662989) (lf 1130531059885998102) (lf 62129722662989) (lf 62129722662989)) (node (lf 3391829) (lf 140747018207246) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899282953) (lf 95662008287262) (lf 1153040261929697302) (lf 4899282953)) (node (lf 12148170899) (lf 13422362654) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 9371909859828724056118) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852679251) (lf 1107994370387132486) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 1135012667535679552) (lf 972886377069330480) (lf 7748434236364146507923)) (node (lf 1466523) (lf 8855392010868080934952) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 139652339056726) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 7305577260705321746440) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 7379472334386467536924) (lf 8781713156148537688168) (lf 86441664369572064459407374)) (node (lf 125358554316932) (lf 116559775957036) (lf 125358554316932) (lf 125358554316932)) (node (lf 7047274535) (lf 85221681004558) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 972854491231944716) (lf 3195173) (lf 3195173))) (node (node (lf 127554691563656) (lf 9298239962830412316700) (lf 127554691563656) (lf 127554691563656)) (node (lf 7449698319) (lf 9372080992216517935150) (lf 7449698319) (lf 7449698319)) (node (lf 139104396091621) (lf 137999715794980) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408225) (lf 9076861011850404134926) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 972858889278717972) (lf 1335431)) (node (lf 59926403915789) (lf 864785690750451742) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 9371846808334429126708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8523735147) (lf 118757658394662) (lf 8523735147) (lf 8523735147))) (node (node (lf 42333143932933) (lf 900814494413422636) (lf 1044925280483147812) (lf 42333143932933)) (node (lf 1098981675319574692) (lf 1144037459110920222) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287332425) (lf 9298122889031309770816) (lf 53332287332425) (lf 53332287332425)) (node (lf 134705544077493) (lf 1044953871208480856) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 14228414548) (lf 1108015258624950320) (lf 954862087049461892)) (node (lf 12685058221) (lf 7084333445201925619756) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 137997836484616) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686305) (lf 972852292208607240) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 95119098552453) (lf 6715425576528734748700) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 8855247898978539700270) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 85222083575828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 6051207674188580175886) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122437) (lf 3391869) (lf 738672805482364950) (lf 1122437)) (node (lf 25841409253391) (lf 1080959575597105182) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564368595) (lf 123157382692916) (lf 14564368595) (lf 14564368595)) (node (lf 1144046262788374702) (lf 16844980272) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 95118293049477) (lf 819754099167117364) (lf 8560262117887677497380) (lf 95118293049477)) (node (lf 135252212596886) (lf 6641611585233067819048) (lf 135252212596886) (lf 135252212596886)) (node (lf 1827037) (lf 138551887888456) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 1099005862830047336) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870385950048390) (lf 756690501989810204) (lf 1153049061244076102) (lf 963870385950048390)) (node (lf 8523341855) (lf 7084369473998944649260) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 1130538755527983112) (lf 1925351) (lf 1925351)) (node (lf 3457285) (lf 1153030365385375752) (lf 3457285) (lf 3457285))) (node (node (lf 88859811120685952419553314) (lf 9297978754052024352796) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107668906121) (lf 8265006131814288850990) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992018976014504) (lf 738675561106538518) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3391821) (lf 9076536752677232869390) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764917767) (lf 810737553593761820) (lf 891795194960723990) (lf 4764917767)) (node (lf 62125695688745) (lf 954863182198259742) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106488855) (lf 109963377180726) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 108862053679174) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171593) (lf 918834384642531382) (lf 140750776483878) (lf 1171593)) (node (lf 1007679) (lf 9371765736944066543656) (lf 1007679) (lf 1007679)) (node (lf 15101305037) (lf 9371909876321398472788) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 140754334695542) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 6641584557038233780252) (lf 140753326932048) (lf 1269907)) (node (lf 15369609417) (lf 7822320301741961707564) (lf 15369609417) (lf 15369609417)) (node (lf 1908965) (lf 1130531059214909452) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 1153051256106614792) (lf 3391773) (lf 3391773))) (node (node (lf 26940786647049) (lf 8855392004271011168284) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980237) (lf 117659421818926) (lf 13758980237) (lf 13758980237)) (node (lf 68726792429645) (lf 1130537656955863062) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408215) (lf 9076689875064563744782) (lf 3408215) (lf 3408215)))) (node (node (node (lf 110512261111943) (lf 112155286855710) (lf 1153049058022850582) (lf 110512261111943)) (node (lf 16308920467) (lf 13690830878) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 131953610063926) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 140754334302278) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329093) (lf 963880277192015939) (lf 1107994367903711280) (lf 1946329093)) (node (lf 2056347) (lf 8855401018067335692328) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 138553498501216) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 8781316786604770230280) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1843393) (lf 8264916049926136627228) (lf 9076870070726705397868) (lf 1843393)) (node (lf 4899528711) (lf 117659287601196) (lf 4899528711) (lf 4899528711)) (node (lf 7986798663) (lf 85221681266702) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 8707754992490189996044) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 9372080982320913285148) (lf 1400875) (lf 1400875)) (node (lf 12322920481182422974478) (lf 8855256909476329340980) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104396091565) (lf 1130531060825522212) (lf 139104396091565) (lf 139104396091565)) (node (lf 3514795) (lf 8707538824106122330132) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 729663413244969092) (lf 3228021) (lf 1098959680724140052) (lf 729663413244969092)) (node (lf 130304812884133) (lf 1008900880973791262) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 112162266251316) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 129752774836262) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887797121271134789636) (lf 1008900880973791267) (lf 7969885242734605287460) (lf 9887797121271134789636)) (node (lf 1098981675319459988) (lf 16912449566) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709622509781) (lf 9298239982621621616704) (lf 123709622509781) (lf 123709622509781)) (node (lf 1103514964915290292) (lf 1130533263338471512) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080563207) (lf 14362001475) (lf 1044943972181082182) (lf 2080563207)) (node (lf 16980091053) (lf 95669054717996) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 137997836746760) (lf 942181) (lf 942181)) (node (lf 1157564759124345024) (lf 140746615472136) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 125905424130181) (lf 7896017197248293535772) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745161) (lf 7084369475098456277038) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 891797948303196180) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408193) (lf 7969669057857863204878) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 1153011674626949142) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 819754091852234782) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916693) (lf 9298239976024551850036) (lf 14295916693) (lf 14295916693)) (node (lf 62129856946281) (lf 127553751547952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046286980775231620) (lf 954862087988478004) (lf 1153049058962374692) (lf 7527046286980775231620)) (node (lf 450613) (lf 7895990182247599030312) (lf 450613) (lf 450613)) (node (lf 1810587) (lf 117661435084876) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 140754334580840) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 188425) (lf 819740897712521244) (lf 1153055658313941062) (lf 188425)) (node (lf 12819292335) (lf 8855256905078282829868) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 698139315498287116) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 1071931485487497224) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 105563585773596) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 9371810776238875213870) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 137998776008726) (lf 15906726059) (lf 15906726059)) (node (lf 3408207) (lf 972855590743490574) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355786375) (lf 954848888547205148) (lf 972859988790345750) (lf 13355786375)) (node (lf 62126769446953) (lf 1135007169977434142) (lf 62126769446953) (lf 62126769446953)) (node (lf 65426780905495) (lf 8855392018564662329398) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347177) (lf 1044943975603830854) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 12215148598) (lf 17180524582) (lf 1543675923)) (node (lf 1548459) (lf 8855337967672552390696) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 138552693194836) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065690684) (lf 5460875831733246869512) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1279055281468424212) (lf 7895963154052764991516) (lf 8707908156658962727000) (lf 1279055281468424212)) (node (lf 15369576581) (lf 7822338316140471222316) (lf 15369576581) (lf 15369576581)) (node (lf 15906676901) (lf 1107970729880502284) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 1153003977374351372) (lf 3522845) (lf 3522845))) (node (node (lf 57727112224777) (lf 8855401011470265925660) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480269) (lf 123156980039726) (lf 15906480269) (lf 15906480269)) (node (lf 110016824881924623630630988) (lf 140754333909014) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359067) (lf 1071934784022380558) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490266249) (lf 1335326) (lf 1153055655092715542) (lf 13490266249)) (node (lf 64324987412501) (lf 1080980466318344222) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 109964048269376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 138004279394384) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 13422362691) (lf 129749620490288) (lf 29139004465157)) (node (lf 4362575901) (lf 8855446054063609479208) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 139654083887216) (lf 15101321431) (lf 15101321431)) (node (lf 140204310388959) (lf 7969669054559328321544) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 319523) (lf 9371720694350722990108) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 9298167914032467279916) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 1044920335231418382) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 140746884251660) (lf 3326247) (lf 3326247))) (node (node (lf 15772000427) (lf 819747494782369822) (lf 15772000427) (lf 15772000427)) (node (lf 5436448841) (lf 7379562419573154644020) (lf 5436448841) (lf 5436448841)) (node (lf 130307497500845) (lf 1098968479434702884) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260771) (lf 738671708118220820) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 1098959680723877908) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1080956277062172702) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 8855301945472603127860) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368015970476) (lf 140754334023716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476787339) (lf 783718705078321192) (lf 972867685371396132) (lf 11476787339)) (node (lf 99517816152213) (lf 1080981565829988382) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 7896161332227578953792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 134150821412944) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626117) (lf 13690830883) (lf 1071975465952673840) (lf 99516339626117)) (node (lf 4094009373) (lf 9298239969427482083368) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 698139315229851656) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 738665111048454152) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466531) (lf 7527055294175667142684) (lf 1466531) (lf 1466531)) (node (lf 126458200121478) (lf 138550008840236) (lf 126458200121478) (lf 126458200121478)) (node (lf 1108016365787996358) (lf 1107970730014720014) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3178801) (lf 9076861010750892507148) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1153040261795479572) (lf 1409392645)) (node (lf 1062952877763674252) (lf 810743593928343582) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972369429) (lf 9298113875234985246772) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192058031) (lf 135250333057062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835723) (lf 819750793317302307) (lf 972867685371740196) (lf 112711552835723)) (node (lf 65424633258007) (lf 7379472340983537303592) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311374647496) (lf 112163608428616) (lf 119311374647496) (lf 119311374647496)) (node (lf 69826975260727) (lf 140751985139800) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145171) (lf 16107044931) (lf 140750776565830) (lf 118209782145171)) (node (lf 4362592287) (lf 7822230229749414133804) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 1062934733338279944) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 1071931485487235080) (lf 3187075) (lf 3187075))) (node (node (lf 8412526040113757855906) (lf 9371756723147742019612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512009) (lf 8855256906177794457646) (lf 13490512009) (lf 13490512009)) (node (lf 128108474212521) (lf 1130531059751780372) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162439) (lf 7305649321597894688782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 3473791) (lf 891795194289455126) (lf 1543577607)) (node (lf 130853629149326) (lf 963869282075574302) (lf 130853629149326) (lf 130853629149326)) (node (lf 134704738771093) (lf 7822284278442500816950) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856716849) (lf 138004682096688) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3154370575) (lf 12080930868) (lf 127550328537126) (lf 3154370575)) (node (lf 434217) (lf 7822230227550390878248) (lf 434217) (lf 434217)) (node (lf 1728715) (lf 131955086458956) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 1108016360619688046) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 729109) (lf 1008892084880654364) (lf 1108004263508508752) (lf 729109)) (node (lf 17248559295) (lf 7896071249239915102252) (lf 17248559295) (lf 17248559295)) (node (lf 7852597349) (lf 85221546786828) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 8781623031379431981064) (lf 3178765) (lf 3178765))) (node (node (lf 3288670247) (lf 8265060165114212745244) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 7822338317239982850094) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 972859991139221526) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 1044913185855242254) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1122313) (lf 1134992876326379548) (lf 8560262110191096102934) (lf 1122313)) (node (lf 3691421747) (lf 12885426206) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 8855401025763917086774) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663525096) (lf 1130534361642156102) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013723795) (lf 12885426211) (lf 1108015258624950310) (lf 12013723795)) (node (lf 1564827) (lf 112161460944936) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 9298239994716249522262) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 1152999579059339272) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960965571011592206) (lf 9371702679952213475356) (lf 9076861052532334362712) (lf 10551960965571011592206)) (node (lf 116561924391044) (lf 9371864818334892130348) (lf 116561924391044) (lf 116561924391044)) (node (lf 7449944167) (lf 738675560569667598) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 1153011673955860492) (lf 3490079) (lf 3490079))) (node (node (lf 128104447385737) (lf 123155772080156) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436399631) (lf 9372026949020989390894) (lf 5436399631) (lf 5436399631)) (node (lf 139104127639757) (lf 891802896575283236) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539291) (lf 9076770939857856561166) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 8707754996888236507156) (lf 1335429)) (node (lf 59926672416805) (lf 783720896249823262) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396716473473078755400) (lf 7896107282434980642868) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8523751535) (lf 138001997414438) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 11275624488) (lf 891802890870849572) (lf 1155085)) (node (lf 134702859460773) (lf 1080987063388209182) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348809) (lf 9371900858127027437632) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461525) (lf 17181139024) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810733704834072708) (lf 963886874261880899) (lf 1071984262045827120) (lf 810733704834072708)) (node (lf 12953559213) (lf 9372080988917983051816) (lf 12953559213) (lf 12953559213)) (node (lf 15101321433) (lf 85221278269448) (lf 15101321433) (lf 15101321433)) (node (lf 141304358904033) (lf 1153011673687425032) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88255274378863047984037892) (lf 95667980976156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 7822230230848925761582) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 1130485979774369812) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 8781316789903305113614) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9003074038853966594068) (lf 9463472261)) (node (lf 26941189316623) (lf 954858784151683102) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623764) (lf 117659824472116) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1144046262788374758) (lf 108862053597232) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11611119757) (lf 963865983540813870) (lf 1098968476817162276) (lf 11611119757)) (node (lf 104465887019158) (lf 8855211866882985787432) (lf 104465887019158) (lf 104465887019158)) (node (lf 778315) (lf 123158724870216) (lf 778315) (lf 778315)) (node (lf 69826975031351) (lf 1130533264412213352) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117659959222418) (lf 17046986878) (lf 1153040265150922822) (lf 117659959222418)) (node (lf 8523341879) (lf 98967589650476) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 1098963530357309448) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 8560181037701221892104) (lf 3326211) (lf 3326211))) (node (node (lf 30239724216359) (lf 7896026204447548293148) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 7527136368864564609070) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 1130537656821645332) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 8707601871202370748430) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 756690501989851164) (lf 1071939182068629526) (lf 2617368583)) (node (lf 35737416622125) (lf 1135006070465789982) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 105565330604086) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 138005219033136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95667109314694) (lf 1144013269854871604) (lf 108857020432422) (lf 95667109314694)) (node (lf 1007677) (lf 7896026211044618059816) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 8855401042256591503444) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 1130538762775740532) (lf 1040507) (lf 1040507))) (node (node (lf 237595) (lf 1144000075715035164) (lf 140753058463824) (lf 237595)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 85221547048972) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 8781713103371979554824) (lf 3244303) (lf 3244303))) (node (node (lf 7046766631) (lf 9371864809538799108124) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 116559910174766) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68727060930637) (lf 1062934734277804054) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424597) (lf 891790796914212878) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205152082650513412) (lf 98966985670686) (lf 8707908120375079010326) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 963882476215304222) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 123157516910646) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896979) (lf 1130538759688732742) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 1144019866924638272) (lf 1044943972181000240) (lf 1220629)) (node (lf 2056371) (lf 116559507521576) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 131956428636256) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529118) (lf 666607517010395144) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1581213) (lf 7527046286976412385308) (lf 9076861061328427384936) (lf 1581213)) (node (lf 1630279) (lf 9298113870836938735660) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 137998239137806) (lf 7986864231) (lf 7986864231)) (node (lf 3227941) (lf 1098955282677366796) (lf 3227941) (lf 3227941))) (node (node (lf 127554691563656) (lf 9372026939125384740892) (lf 127554691563656) (lf 127554691563656)) (node (lf 7449665551) (lf 7084369478396991160372) (lf 7449665551) (lf 7449665551)) (node (lf 132507057823949) (lf 972867689868099620) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440993) (lf 1153052356020912142) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1044916484390387732) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 918828887084204062) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 7822338320538517733428) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 138003205521446) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42334217805837) (lf 918828892922937388) (lf 1098968476816900132) (lf 42334217805837)) (node (lf 1098981675319574676) (lf 16107044894) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288981) (lf 9371909865326282195008) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980628) (lf 1130531064315183192) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087519248516) (lf 14227767363) (lf 140753326932016) (lf 954862087519248516)) (node (lf 12685058205) (lf 7527055302971760164908) (lf 12685058205) (lf 12685058205)) (node (lf 17248821465) (lf 891797947497889800) (lf 17248821465) (lf 17248821465)) (node (lf 141304224686273) (lf 1044909887320277000) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 125905692598437) (lf 7084360458003596869660) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333810761) (lf 98967723868206) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282128667113555558440) (lf 137998641709076) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473723) (lf 675618012652552206) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 61026049810447) (lf 11677319198) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771155) (lf 9298167918430513791028) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788341934) (lf 118757658394672) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112710479093893) (lf 864790095440904244) (lf 8707836070477622345764) (lf 112710479093893)) (node (lf 135252682399894) (lf 6715398561528040243240) (lf 135252682399894) (lf 135252682399894)) (node (lf 1810643) (lf 139651399532616) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 1130537662458789992) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675913) (lf 774704900767727644) (lf 9076861042636729712710) (lf 1543675913)) (node (lf 12953575607) (lf 7822239236948668891180) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 140747891343368) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 972852292208951304) (lf 3482023) (lf 3482023))) (node (node (lf 88859811084653856798556166) (lf 9371765730346996776988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296258696) (lf 8855301942174068244526) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 85222217793558) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 1153011674090078222) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 819740898585133084) (lf 7969885235038023893014) (lf 4765048839)) (node (lf 62126769446959) (lf 1008906378532012062) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254295) (lf 9371846809433940754486) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 138001997496390) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155209) (lf 954863182198366262) (lf 118753162035238) (lf 1155209)) (node (lf 94905178124558540946620442) (lf 105564391079976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 123159530176596) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 7969624018563054534664) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 6715371533333206204444) (lf 140753461166160) (lf 1269899)) (node (lf 13758963845) (lf 7896107278036934131756) (lf 13758963845) (lf 13758963845)) (node (lf 15638241445) (lf 1062934733606715404) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 1153052355618258952) (lf 3440925) (lf 3440925))) (node (node (lf 57727649128485) (lf 116558702215196) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 9298122879135705120814) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429613) (lf 1107970730551590934) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424599) (lf 1153030365788028942) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342520453) (lf 116553870237726) (lf 9076861016248450646038) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 1135019264605519902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 9298239977124063477814) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 118757658394704) (lf 16577880243) (lf 16577880243))) (node (node (lf 3557007381) (lf 1080973872671359048) (lf 140750776483888) (lf 3557007381)) (node (lf 9224227824150015983770) (lf 117659019165736) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1040479) (lf 139653010145376) (lf 1040479) (lf 1040479)) (node (lf 141304358953199) (lf 1153002877594271752) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15033958556) (lf 8855211860285916020764) (lf 1153052362329145452) (lf 15033958556)) (node (lf 98531217821732469624815622) (lf 9371909854331165917228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 137998239399950) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 1153030365653811212) (lf 3227943) (lf 3227943))) (node (node (lf 3154485291) (lf 774711497837576222) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879407054862) (lf 100067638165556) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132507057627309) (lf 1062939682415673380) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539297) (lf 1153003977911222292) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1089541) (lf 3277173) (lf 1107966880113098772) (lf 1089541)) (node (lf 130303739076749) (lf 1080958476085461022) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 9298077846437966217268) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 138004547862566) (lf 8523735087) (lf 8523735087))) (node (node (lf 10537246859) (lf 1080958479508570156) (lf 8560181053094384680996) (lf 10537246859)) (node (lf 1499191) (lf 17046683678) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 9372026958916594040896) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298262528114529304756) (lf 1071975466825269336) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691241495) (lf 1135024762163740739) (lf 1062958370958999622) (lf 3691241495)) (node (lf 16980091037) (lf 9371729710346070769708) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 972862740790706184) (lf 827459) (lf 827459)) (node (lf 1157564759124213952) (lf 891787497708060680) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 99517413499013) (lf 8264952078723155656732) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095304) (lf 7379517380278345973806) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132506789404841) (lf 1130512368053829652) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473729) (lf 9076473702282449567758) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1220741) (lf 3539325) (lf 82466593619990) (lf 1220741)) (node (lf 131403384971407) (lf 864790088797028382) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007239381) (lf 9372026952319524274228) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946257) (lf 138004279394352) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 963869282075697204) (lf 9076861023945032040484) (lf 1171471)) (node (lf 4362526761) (lf 8855220874082240544808) (lf 4362526761) (lf 4362526761)) (node (lf 1827027) (lf 8855446073854818779212) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 1130534364192292972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972877321) (lf 864776894657314844) (lf 1044953867785797712) (lf 5972877321)) (node (lf 17114325175) (lf 100067101294636) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 698140415009931276) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1107960283043332104) (lf 3211529) (lf 3211529))) (node (node (lf 26940786663461) (lf 7896107269240841109532) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980235) (lf 7896107279136445759534) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 891797948437413910) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 1044913185855160334) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134610055) (lf 963856087936163868) (lf 1062931982679932950) (lf 10134610055)) (node (lf 11216124826914795126824) (lf 918839882200645662) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103366625961301253300994070) (lf 116560447045686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153054011731837160) (lf 1130531063107223622) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570224147) (lf 12214362166) (lf 1044953867785797670) (lf 5570224147)) (node (lf 1548443) (lf 109962437656616) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 139652204838996) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719085) (lf 639585919246123016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1279055281468424204) (lf 8264898035527627112476) (lf 8781695132953935151192) (lf 1279055281468424204)) (node (lf 15369674957) (lf 8265060173910305767468) (lf 15369674957) (lf 15369674957)) (node (lf 2007269) (lf 1130538755796418572) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 7305649320498383061004) (lf 3359007) (lf 3359007))) (node (node (lf 3288670217) (lf 117658213859356) (lf 3288670217) (lf 3288670217)) (node (lf 1062970472097464460) (lf 9298167915131978907694) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 90170355662884) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391835) (lf 140747018469390) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900812293645844612) (lf 548894) (lf 1153056754604359702) (lf 900812293645844612)) (node (lf 3557072917) (lf 14227767326) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 9371846814931498893376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415253) (lf 129752774836304) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801187861) (lf 1135017065582231619) (lf 130849266335792) (lf 46732801187861)) (node (lf 8389140541) (lf 123156577386536) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 139654889193596) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106334) (lf 8707538817509052563464) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 6641611578635998052380) (lf 352291) (lf 352291)) (node (lf 126458200129735) (lf 9371954890327439704108) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638257863) (lf 1130531059349127182) (lf 15638257863) (lf 15638257863)) (node (lf 3375405) (lf 8560262104693537964044) (lf 3375405) (lf 3375405))) (node (node (lf 11745452171) (lf 864783491727163422) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 7527136372163099492404) (lf 6510223437) (lf 6510223437)) (node (lf 139104127393965) (lf 1130537657895387172) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309923) (lf 8707601874500905631764) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p37531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ff422292b8a54b421402592d300de1d0c3f4877b0e8a1e643d7834d02fa15e495290b1254606e481c829f25ad4b4e00f802325a54b5e2bc834d0e8a1e643d78377258f114409752a58af205f402592a520724b543a192c70fd20a7c3bd81b8a5ab01bc09b801f25a73ff4222855525a30ebc1b552c78afa15e40be8743258e1fa49689090a54b15e40be804b25a60a7c0dc8773105e1cf40378143003e4a947fe8161088a48ba969c473028604c40708ffca5a31dec0db8231215a196c85952cf845e06da966c34d02fa15e40dc8377053e114436352cb845a033a963c57902fa0d3439f87450e8620c43cc87e90ff61ebc3bd8377036e114411692c70d8d4b2684d857902fa429c02590b10aea1eb43f4877b03720a7c15481452072477c7fe52c78a7619a4319852b0b6e42b22bac34d0aea114c1bb52c58a2e12a2405c80b0ef94b0e004855f08860daa960c44502214ae695c84a4a57f018c95ec13d20714aee3f4877aa573145c85952b78a8a165a95ac5810d9611b629d863888cf11b423384d0a56708c40db52b18a761a5a957c149214d12161d392488907120c25f8484a55b105c24052ab8ce2157c2a052a98abe110c92552a785524a52405c7991016164a952c02500423d82951c57508ba0dda950c7e90e854a7e02d807e856f161402e8384856b0ad417182b6a46705ec919529582fa4a5294ec22d0c691d3e0be82a3039e06e49298598819305f411781b701921ddc413874ea53711c41c25299801a00240955297801204b294ac56d00a606e214ec06107050a6614e82db05314a4e0a886cf09da0cd4378918d02d14a46237837ea51f4a3c605830916454a3e17f82f905f62cc2099c4bb096a0cfc381412f8266004c097528d864e13bc90f46a18592302234dc0e1021d182e35085310d35181e305852f0c0d4a2e41d8781902e1e02944c56b0b2d4a1e2b181aca50b10f426852838ce2157c34c5281867a0aba93fc0e1025949f621084d0a4f71e6440552798ab6470a93bc56b0ada433a0c7c17b005208540c752758ce249b2939c10b052d1b262dc86088d8b1b1429b86c8a4e343f487f863d21f520d616b88351065476619c91d8a4df134c26a836ca4db160437b86c2a4d7106433d47a98f52206e418881aa4d306140fd801ca4cf0a8c0dc5265802a1502931c34d00ae0dda40fc811103d498613582f6a4bf00fc088525d8c6e1cf292dc06f0edb1db4418873ea4b3201c3c5c8270f15495e2ca9255836e494e31b88028f871fa43e15251905e1e1a927c06f0f4e20bc39e524d87360e3468c482d84fe36ba3e7c82d0f9d492e1d89249806a0daa923c5410daa19d42685245875e16aa921c57b0b5920d642187928e6320d439892418fda142291fc82f0f4d48f61518acca47705ec0c75239848618ca91bc57b0b5519ce36a8672a46b1d2c3b746738ce61342919c27f0a9200ac0c852318d261b9a917c0e1022148b61dd83cca43f487c284522b8da6140435e8702a4530544196811f02d1489e0a88331018e05aa8fdc32523f5489634786890a81488e18485db0db94886285921f868a1fcc3fa87a0a43b16e408b521b86761c1290cc7330ec505760a7850908520572374c4e10dd1045e36886e70dd219c42ac85408227044c0068116a42f00fc1b3472b800e1cac39452158a161bcc909d18b0fd51d464168750a4230d04383520f8aaa0d92906c6450ace1662905c549031d482619f8700a40f111c25244498876112426852058aa616b2901c27305ed480626d83dea3ff09ac15851fd807e04528fdc2ff068947e600b812ca3ef038409847078da61c1a8fac183008200728f9c41709a147c61d291e6a3df07e41104d839b0a360c26851eda3d220128f5c56300820da28f4c8310ed9479e2bf83828faf038c17b408d82ae02323afc7d70ebd47768ee875ea3cb183412443f387e6466e39b87648f7f466c3df51e38b7218ba8f0c0e70255477e070812a8f771eec8eec8430fd5476e0848103003947660fc8248a3af471c28551d583f217d4113474b904e1d2a8e9c70d1995474642187ba901f209c40751cf8ce21a5a8e6c4d70632472e36886e88fa7210c3e951c98eaa1fb239bc7370f7d471e8ca87ec8faf210c41947338e661f5a8e2c30f23651c063698700a38716e430148139026194a8e0c5810c5d46fe0fc82448b6b15f42d545b38b6614b42da51bd8a6e14ec31751bb8a5a14bc31751b98e7220f28dbc08f0b8e46ca420c5810d85204e42088431025205639b8814a34b0c1c8d246ef8d9e13dc30786eea36b06140c382f6a36707e411351858d9e183c8c251b1877e13428d7c2dd048946b6368831d0bfe1baa36dc6cd0db546ae3ce8755906e1d528d4c193062a08828d3c0ef0cfa113a8d2c5d10db9468e13591a183f20c5417b519f829e05728ced1950f391fe62af836a8f471dac31bc82f0ee518d631a85350c6d1cee39d87a28e4f1c9c3fc852aa337205c4234783902e1e0a8ccc0e10039465e20b844ea32b20dc41a518f8d9e463a8c9c79b2323210c3af518f89f2054430783350de605ac8c6c8490ecf1fd43b3518b908621028c4c08f044d461e18a8222a30b0ca427b86f30eb70d1442088430f351ce639c875aa307101c275850aa303053c17e815ca2ff0544277832702d145f620383ff198d45ee2e282f109a1) (ReplayFast.packedGroup 6 0x4bac85790b10ad24af485690852122495e0e59256a57b0eac95bc05d2167160c1c150af875611bc15b50ab8b7218020dcc2ad025504c609890a7264a3c1c84285212122072c971903900b6426c2b58131214e0e4492a90ad006203840dc882f1006165c2cc92b7260242cc2a1863b215642bc36f85b9089a180c08a92bd260d4b8e0989322a55f156c97151a3867a468a098d09125d6148484d856b1e0e16240f58131071200d49a69347215640e42ad8139255e0daa098d08521363c1c0988ffd02724d1c81c5307862a49a411052eb9e0e14842a392a9215d1df63cc877c8f4f073c98341b982fa0d343b987a703724bac1bb5351839642429a7c5170ccd4d362909085039e3c1c2c4864b03d6164c9a38803207220bc3b99306a6970384917801d0162138c98fc3bf07bd04c698f8f070a4215ac0e78597100620bc3b993072072016c0708130a63f3c1c2a1931ea4ab072c0be920d046249529a4c0d51e0d4c162c09304a4af05f4118864524ad4d1e01a83b1253d4d160e7926724a6165a948c58525214d0e21592b98fda1f3641b87cca50b0d3495c444b88964a12783cf0721214d060be81b8a60f05f42b69306a57b00ec95e53058dee1b0295ec5210ad64a2495b8543260a42aa95cc45506ed3c1e783814925714ace0be92b2a5734ae48538f07257a4ae4783813d028640e47fe933f80c649fa99ec56d259d4af623892bca67701841c352b9a572429a980c54725114ae68428f072136012c29083950ad60d340f1813d20724ae4239845121624c041bb52b9a5723c1a99cc5b90dee18ba99bc5bb09a14cd61a984a48e871fa43a1806ea4f71d1493d8594a66749ec3a2478d8e86097c3f4878ca57f1df4295879910014a6e031929a887310e426850a980c611ec1c2472989b6113a290c729215215fc2908389257e4cc602e8382a57f3c1c39492bf0e5214841c491e7215148562769214a61f050481c4f61a61e3d82406c83110194c9e01a807ea5cb494412f52d5819e08b412f4729a1364b548548521214e15541c483931e0e00d41b590850af2015c84881c70e52113485792e50b5615f4858845305464c9a972d091038e05f406a8fa9045e06dc92892e4a5ab4b5484d52f7806201fa968c55525a14b56854855525a920863be86870f32208296ad2d51e0e421484881c70af2015c0be8521071242a497b8fa9045e06dc3b9882f0f0e4b942d5857b07de42b2098c05702614b9631d90a925ca097c855821126614bde96a80d51e0d4b56290838925aa11140a18ffca5a3111496852d5a166145c255479390861e4c16b52af888a3ff2290d0a90a424abc0308fa900ba3c1c0319039210a010c97b9091075215fc0e492d50e861fa43bd92cf0aee4a4485852af8a424abc854533181ae3d8298fc44524954b3e0be81c9259d4c5e0378579069a1d143a187990fd21ebc3bd837702464b5a969c6710d814abe957805b20724c8c02d83b500e2421481c82a1262d4b3622a931ea55f3c1c84d92af00864af48428579039a05f4969806f259a1d0c85887e908e61dec96b829f025d4cbe2a885b90cae1812996c53b0c654c7e1a681cd0af24c7c995c2a125ad1ca699290a68a43148478390a90e524ca62bf83ad07054c9e933866b10571ac4415877ca607015c9815325828e3ff2991c141214d4c8618782208e531484783872921514c3e10890aa8e53426c98783b300fe00c40178ffd1ec204e481c80d521223ea484281c70e514c3e842930f21214c7e95d8376a61f06f498f903901ae4c3c7b04131a5ae499c14f813121614c7e2bc8057069a0a8496b877d01ae03543cc8f611f521ebc04080c902420dda98ec52f0c654c6e2be85aca633131c260847ca61f4c3c394c57900ae05f41a6822f010206dc3ba877d10621e6439487af06ee114493f812d1ffa036c0138006a62f421406a90911f52071c1178acd15764c569409313867a4c461758242a61f03547d45251a4a21dca986c2dd04854c2e1d992f8a6130a943585307854206e2982c3dd06d94b8e01d92e2a60715d4980d2bb24cf05f4933529b8afe0ea494d52ff8a72007297ac34d05524a8c96b92bba5761eb2976c55100760e94971c3dd06d14b661ed861987aa1342098c47302611486854861925ea1482966c049054606e43b9882f0e7a4bb403752c9809615d2290d2d90a42146c84d804b259a15ec2be9085215a4b24969806f0e861fa43bd92e3036d4b3695792ff0a864b3297fd1f1213642ac2a590af0a3e146c957804b25a60ebc221806f0e8a1e643d7837708a2129a30cd2f50c3120ae3cc882a8ff720c43fd852aa5fb2064411c82f10454bee2bf83a525f315542d852f7827e429a97ac1df2121186685492d90c314a960be804924cf15dc9334619a54a42a430c9084a5e716e431952f18cae4bbe2bd86328c33426c30c92eda5a64aba975c451053e04c230cc57902fa012c1a6806f0e7e1d143a188310f321fa43fd87af0ef64b5c0db82a3045a1862974c65723c54b3697292448c3342c42be92cd0a7619a42958619215a4b9e32b8632a5634ac430052e58cba42ca952d0a925b24a92971c23121214b8637b8634a5bf1d543b052dd84020bda96cd2d9255d4b6e0be8577055206e296cc57f07520e0a952d0ab2152426c95292aea5a300fc96852d782fa15e40dc52b98286)) (q (ReplayFast.packedGroup 6 0x4a129b2d37126b64aa48bc854721ce15b488a81c726ca165a9bad2a922f11f263e787c8a6e715840d55371871a454a9b7c26b067a0aca92cc25f24b2166a9b6c52d07054dae019807ea6d30c548d95365900618dc9189364a6bb4d748a953678aae06a29b2c0d51fd94d7e8f488050b294d6e06a915326b641dc7f6805b26be0f9c1f49285226d4d8e404859aa6c3035c1ef535f874e4d761f39136a6b705048b353598c8a4a129abc45507160dda975c57b25d54d562b181aaa6a70b9411353458ac606a2987c05d2651069601981a4a50b42cc8ba522ba26e01748f34acf856a0a84567517b8ada07440db50838dee45ea220c5f70cc110e622084389f6f09e40894fb580aa4a127d8c33706953ebe28487910fd93eb6135829284c30b041304fab840215027d3c44d06d93e8e29a86008ee7071c3fa42b7a1060adc3b983b11f551dce8418fa302620adc91583a71f4e1dcc7d28faf07663eb27d7c3891f5e42040e585790b32200c7db85790c6e48fc9a081b70aea0a7c1168fb50dee4ad27d7c64f0c9a191c7d68faf268a3ec2919c1c7260546962c091a4a1074c3c15b9233074e420a919c131056e0e9c1d99232a6a312446725233871248ca9a6c50302ed4d268dd9242a68b15ec2a886570b5948ce9199344a06f072c81b5345a11e40dc84f533d867e0bda995d1bd0d954c9626b86e2a6471d548c0530780b649fa94ac583070d1e9e02987a6a48b1e5c3a9522b80fa0ada81bd2310c9e18dc9674ffb820a03b27cac5470b2d30163389304856f0adc6028ffb206e3e949158fa31f2a071c7d9522ba5463e9c7d185791f2a014c0de87f50ef61eb41bb8455248940de09883e7180a3fec9519037214a4b149834ffb856e30147fd8f951f463eb47d281cb03d63eca913d34125760dda81dc44506d53fee15b8c0502624b240f58ffb01ae0f9c84f9083211e3d7c919856d01022b6c064c12101913fee1f390369f672b6c0908a009f1308bc0db42b79ff63e8c6028ffb1f2a04c481d82b725a204e47c442b7a44e3eb402e82b7245615b401a92a91f6a3ec403f8fb30552190c0de854710164a527fdd03b25923fec987c3e702614c0601a921b8aaa0da281dc1312076486c7d592a307163e9a81dc131180a4c0481d83e7260f050484e5301806a017441b92f583d601fa975c65b0b554b8e2be92d2a5af096c8c252cf9006166e2cd851b0b311cae06e802701021caa966c44d0ff14b2602e8380a547017441b503ba0760e2c81b5287877e0232935cde71bd2134292bc2eb05714956396877aa48b3eac9628fb6a467427c84181cb211d48c6027822f0ada06da916c7c3101148ae2c18384a44f3eb41c68fa6a4373eac1cb8fac980b04c490d8c04a4474aec854521ba58a016c1c08ffb07ce3eda905c51721313fee254851721493016098805b070249fc60283e71f56051c7c44c05a13a051c7fd4bf3980a0b045f951ad8ab60da2851d0811f4e0fa4851409f813e00728d2d1bd0d8145ee8de9304a1030f9c1f28fb09087210c84a81c72111210e0e781e1210120de2bf83848193013c064474f8ada1d3a418c56d24ad20be2b69254905315b49a2482780ae4b3240bc6d722f52046022933c9003012496747ff80ae4bd23fec34d25451fd602b932a8fe705ec90547e98d9a488a3f3c6d124611f961ff922c8fc71554922416b82a205aa0c6c17b031906460bd819082bf053c0af415b829e056a0b6c15102d905a60a8816882cf05440b341bb82fa06ea0d9c17d03650dde1a68376836f05f40db41b582fa06d237ac6cf0de91bc636786f08f4b1b348d246dd8d9a1b72379c6cf0de51da63d287688ebb1e943ae47958fea1e523dcc7f50fe51e663fa87b884d31e64134472f8f321cba3a2c7990e891e3e3f4878e8e5b1fa439647ad8fd21eb23a6c7e90e9900b640b802c8f6f205c3db4791906e1e4239ac8370e691ed641b87b48f2f210c3cb472590221c923f0c81110511f0641387c08e9320c43a44007905e001a295c8010a551f7e3ff852a8fbb1ff429544b38fce12ca3e4c7e109651f1e3f184b28f2f1f7425947958fca12ca3c8c7df096510563e484148f1f1f1c20a42d78f2e0b5a39ac79505ad09a63c882688e4b1e3c134402d8e6a00b2003c725000d1cb639680068e5f1cbc00350b18a76180a856c58306fd42a602b92d6a14f0e4c964509b83064a1a848c6d524d5063e2a6818e8dd31b44374508589f2489a7fec1db24653ea6369921a81db0554076467b8daa19ea102c18504091bfe36986fe8e071b4c38147058da61c120b1c15302c506b60c181ac8357060c0d541a78306069a0d4c1830351171636b85c48dcf1b4437346e58da21b92371c6d10dc509de0c38276834b060c0d246eb8da21baa7b0c30b0db537b62c290a89bd70cfc915478789c246b23b9c05100ae3e8a115c2eb05ca0ac2098c22b213604c402887728a43105c23e422b84560e9c783422ba10a3c1c7fe805b0a420e041c1847508f214b42c190ad26a208ac3b9d3491f5108ae78385210ada05f46f58ded009e08ec0db8773105e1e1c01a848506d2136c268909107aa0f4c3228f6104bd089611282dd045540e61d383829ffb40e48428053214e0e24783908500a604c402e85210b1204e47fe81eb25ed429e858930f214d4af601a83a700fd42c678381310a42) (q (ReplayFast.packedGroup 6 0x137418c87e6a877025c0af54398b5207b40c1801d033a1502a1bc5e30bde1502a1ac6d7286716fc2685431830a090aa17c4ed0d9e053c3c8542d8906121c20b84aaa8570a44a05542983fe0922a13c5ed0bc21502a12c68b0d221502a11c5370a5a1a723ecc7370fb150868ee850ca83f4e240b1541d8abe4e241b580b7816e058aa0dc4c709821202a0cc16b282f477428453c78d9a4f1aa0ac5bb0785504e18f86e6a823104c246842ea7cb13949f2540f85ba0b649da540d9e1a42ec0e8908aa81715840d65409896210b2125c5010e05091e12582e5048d501e9ca87e8a80b104c3cb54038e1e4fe631493f8a78f4f1c36e540198220aec62a53ff867a4ff61158244a7f7155c0d648138802204a9fcc3410e094fbe26b93eea7ef107c07653e18626472a41cd3e110714fd630893f3866a13ec37953f18a023ea29d4c0ef27514fbe38c91caa7db19d421151e5817e47923c2c23d0ece1e129f5c2dd05b20b6c12293e98dee0ac29f3c5610aba1baa9f2c31f23950f3e1dd83ce90270ca430784f710254f8e27f8706a7c31f3c21745e58be217942a053df86521bc29d9c4f727654f7618286850db54f6e0c9826d05254ee626b831d09fe1c2c19f91cb0e061c142f493b8a73f0c749cf53d381564f4a9ecc4f9066a4eca9ebc19305254f5630886f2a7a7028400e53d1832607a29e7c26b052d4f3626083dea79707e406753c98ab60daa9e3c79510794f16351811905694f0e8ce86dca783113c9dfc4c707bd1e663cc83caa77b0eec1e5539f89ae4e7a9ddc55f06d14ee62c08116a76f462c37953b5819a090a9cfc715273d4ece30786f282db13e4063816ca7630c2c2e386dca75f064c9d686df04454eb60c98294a757105c23f53a98cfa0a5a1fbc3bb07ed4e7e2fa91caa72b20f43dc8504a71b17dc9bec0b3044d204e40986f2a657466c1fb528b8b024caa10bc5d10f4a4a2c10b535d866a1bc49add18d02d51efe3df83f0a68f187c37952cd81ee467a951c6f30f7e0fda913c2eb04454666658849919b145e62ed89eca2eb0ce4124516f886e13428b3c6af0de1454e3db8758a26f161499847998f3220f288ac3c309a1439e11090bf83fa180283bc4470c153fb608c86a30565069e2ab81a69f6f018c1c04f5383a64d921d6c3ad25453b0e02f91989d8315e40db477fa4b64d922ccc05f02590cae09190a886031524012873f0e7a47a431b87f3032245ec18081f704cd0b5e012925b2731099e2b6804922f64d04133832b047a1e0c16b423989fe1c0a04cc061216500ae2cc802b1ea6026411c838921664d6c89b42398132166411c91370b060e1c9cf9394847300ac7a9937d0132439c8ba80e10af200ac7a98049268e04b48ef8451053e489a11ac7430ef5026604c805f22e902669d490e700563d4c7f680451d823b0c04c9347271a459c968916f1f6e42fc012823522a601ba11ac549004a15b4022873f0e7a47a431b87f3032220448bd934104ce0c0411a82390f261dfc10c4fb7a75200fc9c691671fda158c81d935c81334ea401f90e71fda00ac7a9907722de07442b693ab259a45e42a3809922ce0e747c393330b2d026683b916f275200fc9d592cd22f2151c873856d00563d4c0e88fed010211141b583670ac60f1485f80990eea445204cc02b1ea600843a491e9013206440ac8fb6a7570e249d5532d8a6e4cb29d5d0e700563d4c7f6907722de15b40e88f870e7a18dc88ac801222941de7f6935d27520e94968916700563d4c8f38063027e41da9d4c02b26fa3d4a9d3c03903514e962ab9242a727158c9c953a3807203629d0c03d0ac20a440d5539f88e245d29cec03b06cd40ee1d1903aa73711e41c353998a924d929cbc56300820db29c8c06f26c74a849b1538f8f16097a9b8c56b072a00942a4927aa6bf17041025175a6e241da818c53b0a5e1a722b3c5490ace19149af93649f0f0084022806e8b3340c48b79175271e3e1c9508809272245d4818916f0ace4d1c2cc4f8780563d4c7c3804921cd4e568b3938d805605247a94f87a72200ac7a9938d1f0e00849a3806ea72701041b5527ba4f601ba9c8d03122de00ac8a98f5288d311a423284d0a2a70e6c8a9538f8c8a44529c6d17522a60fa40698feca717111490b5389807e4b32959c57325654e0e1409382a70f154c2d5503180563d4c0a4814322ce4b44818538580c6479a9bdc57300424dea9c1c54f03214e061de85c4a6ff09ac159537d828640c29bdc23b26f301bc9bbd25d036d4dd61d485b0a6e300ac09e8f52a6b70e3c8a9534780563d4c0ef9114a50b193c1c68594a457001c3a3c747013500ae9ad90e7250a45bc1da802b0af248aa015d34700554d96014820d24754d1e9ad9347217e153c9ba5347a50a45bc88a90e7038e4d6c0f3936520ee0ad41508ad080574a148b7911521ce071c9a39077056a0a849ac877523d200ac85f81e715a100ae942916f222a439c0e3935b25524b448bc9031050600aa9a3d28522de445487381c726b64a6c89b805701aa3fb47c4877523d24d1a9b2c3b50066079c94f5347a50a45bc88a90e7038e4d6c95492d1268e45e481881e7050642fc015c02b03214d6602982a126814a1688a90e7038e4d6c2b69365226e01741d5935926e2164c4018637250a014c83b847125914dc69ad854726e94a162b681b70462) (ReplayFast.packedGroup 6 0x2fc18041799c7a060c6f18e09038a0ec40f5888a812305540ab9365003a173471b82df05e2060c1109365000615446a38e330306378c0148e0905be054c17692d1075e36641b584431c920a6c2a7828510aa224c0488179038222220bcc84b02a6215470481831bc605e40de945b0322344c3b880d51ada03c4027872c8b9b351c0c18de300524d9497f800312d206f42e6838928920ecc7178d13009651bc39e806e8b9b15442e6496992d2344ca3893291c5d51c6a38838b1c6551c64b48d130306378c70481c10766222aa37ce0900ae15e40c18de302aa18dc91f8fb506ee36ec2288135053e070485449699a8e060c6f180291c124d9497f800300ce070c0248969071203641d2927b1c5d4bfe0aa815725fd51b612280cea8d314d4304544d8292344a9b2c0030aa24d941d7944d0b9b17342d554678cae16aaa2dc04928b638bc2bc838f07ce4de46b6544d85e20b9c0ab857b0afe39141228e2f07de51324b4c5510b5e173632e8e50800717344b48041006a378c68981d90b9a25a47208d4726ca01046f18215006a344c00f818f0ede1dc43a592a128ce38f471983c90736026c001806ea8cf010401f83af1a8e39046f182151b320b7c1788227099e12f417683df1c66483c1e484431c920a6c1428b24a8b74a6c09b8dbaa6cb00d4689803f1b32051471b49698b9a25a401a803f1a4e050c6d44e0582a638145ae49698b9a00d44b44e0581f225ba4b4ce050b9a516c4b4936528d950fe040809aa6cb347c10882df05e2089c26784bd07be346c1e480d926ca054c4b7803f1a0e0d6c07c8b5ca6cb2d4c04c838b1a2d381616f82f1044e1734a2d896928da084426784bd006a0f7c68d864d07922d8406c94691c0a2d4c04c8d17071a348c8f6c65b1a6d38162a683af0746348c68b81d70ad64a148f6818e92d305540ab91f512d2353c32680670b9a007ca1f8d410a9a0754702943f2476350293dc57926f12c9e025864b0a8a078c1ca856b24f525a64b4821100ce173459383c91cf6010432581e302624e64702c76f0f16097c116944f01b12c9e59384cf097a0f7c4b4806728b6173400f82df05e2089c06c8e051cf639540f1809907123844024856d26f138161088e051d0f0e241cd80991cb9381601f804102a625bc5a9835b16ba2d9ca28944915512d9e07c8d9c964f133c25e83df12d20844033945b0b9a0b7c178822706de2c9c50b80d9017e3814326838f16c22d4c33383b70a2e12245af84ef28320cc419a8b170c522d9a702c04b02aa055c73d864b03c64dc48fa8130964f012c1e48e7b0082192c0f19371026125a6108945b0b9a007c16f82f1044e133c0a984bd05da38140c4817b0a9a07549b2876b28ce0f7c593834d00961dfc1c78e87007e0a6c6d0828512d22c9404980f1000d2c9ea33857b00ce007ca37838901b20264593865b1ce151be0ea854d26ca1dc4950876f0e9608443bf8f870006026c1e48d751caa0e9404c4b2785be084417882270fc639a40c482df097a0bb42658e59007e0a6c6ce844f050a10a4593546783aa15349b2876f0e96084400f94670136000c3bf83890aa6019c06c809925d63a3c1c78e70a8d751ac72a83991cb151ae1c783931ced519e0ea854d003e0f2401f946707120e943bf804b1ca9519e1e483c5241e110c6d081451ced38160aa81571c0a47d403381e89c0b0844033945b05be0bc4113944b28a6381432d8aaf0c9a04c2a2ec06701b1516ea2d81df28b617340e99468a8b7516c11685cd28ce5174a35946d806a340aa35c6410422097c3c491e9031e51a602080351a15519ea2d822d0b9a007ca25943f28c6153491d876f0f16097c320864d1d0551860a18d9ca8b7512ca30945b1a16518c2e6546589de5062a31c143007e3642a2dd4612896514ca3182df05e2089c2e6944b28b616dca1f86410a9a063c3b7880f0bbe0f243c5945f02ae033c6ba5463a8c20b7c17882270b9a512ca2d943f003e3504681854d03aa48ec3b586371a8601249595461806a1732a2fc23304bd516ea1f8df928b6517601a8d2aa8b7356400f81d5031e1dbc3a58d59099e12f41ef8e830792133c26284bd0996055c58b8a17013603040678d82a4a308c42b9804904be49440db543fa8b650fc6ab545b841a08446fb5459a8b208cc1178e20a8b3133c26284bd099635a4a2bc2311b05513e0ab80cea89b033c6b645cd85be0bc411384cf097a17347208d4728960f7c6f18215112e0f24719544b82aa055c8fa543982aa055ca1c45cda89a05540ab85cd041e0844a21d1f51a814de60ab80cf045a4de2a1cc1830039225e0aa8157112e00722e6d44d05be0bc411384cf02aa12f40ab91f5003a14e4a2783df112e5154442944b00fa22141c4815310a214f429c853f02aa055ca1c889f0b9a10046a78d1b0262395404a9442a8ab51441d99453a8a606fc0ea8d0ea8a7377c0e48d0aa8a351440eb81cb1bbd51466f981bf1c31513e0ab8155003a14cc26784bd289d513616f82f1044e133c0aa84bd02ae355c70e801d030614cc6fb820d037e2214a26944f87be0da2a26c2df05e2089c26784bd289a0f7c44b544d8a7a14e429f815502ae01f4a1c889f080239faa25c38328930e9c1d281eca88f16240f8544582923542a21c04b0efd51060aa815711220072a1fc20f1a8150f609081668fcf)))) (q (q (ReplayFast.packedGroup 6 0x195c2bd8633013a346c72a804b05ae0bc4173824324f63842214cd010122011c47b80030712063204ec09d08520b5c20083fd01220f140238d0111ee000c178815505be0b9c0ab91f504424cbc3a4877f1cca0fa4a368d708eff133c26284bd0996055c02583e507ce37e46c181d5041a033c037822d0f191d263bf8d4a85af05540ab91f505ad10a604e83c50122011c68088f700060bc40aa82df02ae345c8fa8221265e1d2204ec15502ae027421491f51a1510a616f82f10312088404e80910006011c68088f70aa205540a984291a0e214432b857b265e00fc1ad83530221214668b874987ca34aa214c2df05e206241108d0301220834680804711ee000c07784291a56191c70045cda8da0362214c2df05e206241108d030122083400180471a0223dc2a8815502ae16e432b857b265e180c1ad8353075e0d5c68f801d113210a469b86df1a5d0d6e0f485ae831b15442e6409d800602440238d0111ee15442678155098a12f4265815706b60e241c7946b1a964b448fa8d9d24d60754106809d031a39942e6c657246d06360ab864728be097c9658d70813b00843c4874923d2027407b818c86b70244680835b1a96077c2e6477f87ca35622e6c15502ae510c02580251a860f9c2bc93791a750d6e72480911d8e075416f82f1031208842e68d0102a61dfc4b7889716a6036401f835b16ba38146ca8d9c8eff0b7c17881890442024400180471a0223dc2a8815502a6055c4b6801d0a7a214444a80d906a616a444c86030efe04446ca477f83aa00847068e7100921b7c3bf854f1cd125b616f82f1031208840488d0102a600fc1ab836112da2d5406c8b671b2b0754010804b0efe01bc28d873f23d206349bc80ff1b2917360aa8157110a2aa42e68aa69d8f024468084cf098a12f4265944b24d600847c34ec5898a0b9c32e86570e0a3b149718ec69f0f012ca298ffc9c93024410680211a02077c7248f8728963ff66ef83e70af24de46b34f87841a05540ab91f51bcd3926680804b1bce50e401e946096b336fc09b8d9c91ef05540ab8d5316b2354c6918e7b1cba05540ab88f71c92012c1c7802103aa01bc3bf873f0a361d24a1f8d7d26f23862724c04b071e00840aa815723ea37cc0ea820d00de1d043c583e708024b546be4e019a0e0b7c176829304fe2cb46f7c65d1a6d36d6037925d256534068f8836f008e02440aa81571aa6348c73d8e19004207240248d011d6247d46f980d91d0e1dfc28d93789a0301240e4815502ae191c11892b30eee1e2c12f8b59841a23de8fa8df291134bfc2d5456783d216ca180d23501350b5e01280211a81098e01e942a8427012c92790a682f315ec317404782f2011c1c482131a360e347248d168427011c0bc838907360e547248e5482f305540ab91f5008e02440a981791a0634ac6858d1b0c8a08340eb9399072e1dbc68f878b04c60d0c0bb85171a6d05e60f1839b1a9e3a0c0988645041a4e643b7878b04be08c470840478122159c0f18301008e35446a7864f16b238046a08549004a340495088090b2a15942b4888902f1011e0aa815723ea02442b381e306020b5c7c38213273236d43b892a1008d084e048856705ae3e1c109830102aa055c6f781310c9e0e8c47b94630039392604c80d885af00840f1856b00960b5c7fe42138122159c0f183010c763924010821328963e1c2b5804b12d23ff609883e71ace4de46ef4f8783c6133c26284bd099649ac16b80491c19084e2b38091060239240aa8157042636d48fa8dee9b6b078c16b80491c29084e04883010ace392431d8f872896084c09e8db48c1314ec3044047804201bc0248047042636da7c3c1e3041a4e6416b876f008a011c3c5825f045a084ca278d629c9318ec0f18d5116b238046a080251a024a84404863b03c6166a680c06f008e3402700c1e316b205540ab8183003a00f469e81371a03084c69f4b5982aa055c8fa8d411a9625a602593709063015c418489f88a204b2445c6590b024ce2444c46f070d212e0eb93988acf340c048800305e2055416f815723ea0884685820d03ae159c69585b91096196469b484b8ab605540ab86051a36193c5ac889f0b9b0d5c00e4301812205540ab81491a0647d468581d7273247a4402815702aa47d468581d70b36193c68d417983c6357470082d70092389a0a6c15502a600f40884091829a51340488e3d029a05e410481831bc638240f5854903b615b44458597100651bc1d38e2e841300d40aa8157003905e61cb8e32829b024471e814d04120794689803302f108260488e3d029a082401a8d13073638ca109c15508e204b2104c14d006a024471e814d003e344c104821300dd099e0cf822084271cfc8f48041007e378c7fe8d9884130124704417983b6378a0a6ce37012238f46808d47000605540a681571c6600740c185331bc6382401485490ada07140bc83010b2a2014401880923d218dc950923b0322084c10485cd2792492c1d18d131c5e0f947c382668b9b11142218d99050a3922180c1831bc614cc16f82ed07120dac22284431b320a6c1808e4882f3000c048815702aa0074299853d05be0bc40c182211bc60bb431d86031ca21b7c724817907120dac2228d9905360c0614288c682f338cc71e86430306378c70481c51a8e00a4680814d02f2344c024806f01b2) (q (ReplayFast.packedGroup 6 0x2d7600f80251bc62aa61ee821f0179224669788911552383471083e51c212aa61da804728ba22446978d331552017c6a0804700860ed4037873d0c6e45ec5ae823112d92d76023805f027a3742554c047008638f46a98e191d6200846da48919aae000c2dc804728ba017c69783b515522d744488e5d1c32372c3ff87a31d712246697945d1552011c02f804300120ed469d877b25421eb403780210046352c69f8d3d112215ac7da8d509a770ed4697945d1aae2aa45ae80030b72011c02f87a31a7638346df92a71cd934ee023945d00be010c1da8d431a760084037873d247e35643278e111b861ffc7454d599b761ff47264aa9955239ec1ca8e549aaf000c2dc804728ba017c69780431ab235740668d569abb011c00a80030ab615026acc63b076a160469d8e5d1a9638346df8e551cda00841cd8235254d34ee1da8d430042356469d8e191b961ffc75c4d59872a4e426a1cd531a7e350c6ae83950ffd355e023945d00be355c6a0c0211a81355e1da8047008634bca2e805f000619647388d571a76386498b8dca9aaf14dc00186590c7616e40238043076a131417383950ad601bc95088090c72165438185470ce23b426a0c13d1a7d18c66c385811b1616e437b86590c6134ce69983951a770e3c73d4d339cba0e6c72a4d2f808e019c69545738ae64acc0db823b1ad934ae03080d89a4f475c36e4d0b9c2208bc6ba43b580060ed40de8d0b1a0e1dcc0e681df1c11341e01c8d069a170ed4684d4531c12378c0e18d129a0f157410f81a8876b0ed402d8b52876b0ed401888911a0d340e0398b52876b340c2a881bd05be131417684cb16c2341c1da807f00b20174954829703563424243857d261534261da92c5056e074c7284d079a0e05046db81c71b75341e71b81c71c29340e6818e3d038e3862681c1e1039e3822068c0d1008d2d86004802f008d2d4e06b8046912f38cc44b8d6c8f4716043194003800639fa3c6c7a32475000e3c6800301ae355a3c6c78d1b022d4c1f38e6096a72d846fb8d27004a39040ea878d1b0201145a9806f0e7a18dc17882e71c3a090c0f49231045e2aec1d28eac9a030e949754b67a4b648ea5b0c15502ae47d45b08e610f1a0f9c6c04b6180c601745b34b5387360e645b08ead1d32373c9688b5296cf373c09e8d2696a704dc6d4478d8006034c6ab400396a6349c5b38d81011e000c02f878c96a72d9c6c0808f16a52d9e0478b671a4e0f9c730805d00052d9e05f808f28b92d861c7839b07323984756929b1d312d76066804696ab13ec0b54b5380b2000a593c061289d2aa61c78e8695474acc7084a0186161b724b6ce3307ca38ba47bc1250d5e375a454cabb018e280244cc895112f0fa41f38e64912b133c26284bd099635d46c183e51ae122460aa81532581221e3ae883f0db922160108b268f1b04f46e74773808e0024689877305be0bc43c682270086349c6818211110a47b46818d270422133c25e8d1b07be19341e48b60910b343c68982f105ce34ac12282310c8222140de88928f1b344c448878d1a56191c68d478d8ee6011c3c688871a0922463b980470f1a3414687805f1a120b9c1768895055e0a844488d0f1a260bc41738d2b048a08c46f78ba6912b343c0e38d12910f15ec44348918ee606341c48890912708c497292b29123346c3b980470f1a341402f8d091a1e018468b87ff07ca34cc695857d110f195c2dc80cd0c651dce023878d1a0a018468b8d0f0af2017c6848d031a26005469181cb110e08c46958d1b071a1ffc6998581112216e49558d2f0a8e4a1440186370ee522466918d1b1a26343c0e58d03099e0bc416f84bd044e349c1ef8211079207c455448879a0a343c6898d230396018468b857900be010c00a81b70eee18dc3c5880310a2349c06688871a36072c2bc928507ca151c6958d2f0b72160495548879a12343c68b84c505ce0bb42658d330572121c22e82a9174522169b3945315452146108864b04bd209e222829703591e3605f80d88eff15442d747498726209a2e6c481259114f64258285a71e1dba023c77f008d08261d380988123133c26284bd0996352c106926a808f0a1416f82f128960884023809100060b9c121853d041251643a494510f1a00a4106885110961dbc3a5855b006a173403e8369078a50fc6b8803525fe40e2428cd7d045e38623c6cddf045e359a3a4c5b925e10826048853d05ce0bc4121828505be512c1108047041214e4448820d2072379a104c209008d14f617382f104860a14a2580470122352c6a18d3b1a8206fc117815502ae00d497f801d070601f444342858e921dfc14283e71a750a16178877f05be512c1108749008e024400182e705e2090c142815502ae00d497f801d0a7a1e34a2c92e728a2221403e8851112922164428851841a0f9c6b3478d915201f4a2a8886850b05540ab803525fe007429e828525ce5164448820d21010a1616f82ed07120e341c593c91be63a542218445041a3ad46d2829b050a224a3bfc0d5008d1d26023815502ae1d240c1803300391d267088d4f008e024417882df05ce0884098820d037e03541218d75045e2a8c03b94408b9b05540ab8885003910a606a8242808f0bc41738157008e173216bc281154902766d081371b85011e04e8d1b0122077c21480030b7202440238d0111ee) (ReplayFast.packedGroup 6 0x1dce2298f9c8e8700fc22593c88e7f17fc374472b868218a438043d987a60f642684631807e3e9a265c05b23ed0ed67da92bb26b10ea6090812314b50cae0aa81570fe5063623786c481a31564958409d80120e0a048d2c30705011602f80ce8087000c02280430ee6027404892ed1a2d024602180451a3602441d4409d808a010c68d8d231a26193c0488d050ee60ed4001815302ae0274687822f24621ddc1ee878b017a081c12f409d80761dca048c0450656010e021805901a1010e0218b5300ba024472c8d7907ce39da048c09116a601c402d805d098a132c021847f05ce0bc412183b5013a39543a18dc308aa2af204ec38900060e2c1cb8d711cba06341f48e648123010c1da8b5305e2131417384cb00ba01cc02d8071048611fc55d8fb31b7636dc1178d6280870244021805d16a5024639f83a300871dfc5a98b61013a22241da800305be0bb402c88910086383472a8d71246208bc32787770f16097c2ad92a924964abc10388270121010e1da809d05ce0bc402c8243098a133c02d8003097a132c0218d751ad2358c1c683e50ffe18c46c14043876a222404e889105ce0bc402c824300b6010c408834d076a000c1c68e111b86156c92592af02fa48c42228d4f0eea1cac6d0489185ce0bc402c82431c5e38cc6b6838d102301c4454409d813a39740228d231cf620445a948899a061dfa408c05907ce35f23bfc0450ee6345c68d83e701a634123a1cd0b1c650ea61f38d04813b0ebc04e432b81a61dca04ec003031a027211ac0d703d1027604e80030aa201141da82f1098a0b9c17684cb048a0cac11a873f00b2016ca2c80710efe15f438382b1090e0ea239fc04500064abc3b94235846a000a195cd130656011c0178888865738bc722805907de35b204ec045076a000c17884c505ce0bb4265865d0cae1c1404e857d0b3e091419580470ee6016402d848705720ea4a2c8896875327e45618abd11ee2ada04ec003013a08d69578046813b000c95780030aa201143b980710b61011611a83a928d6000c11a83a90712011403392af25a2011c06c805f013a0e3c5ac457187de39521d4c067075234ac02343a9846a0e24195d2af000508d619587430ae208d400183a9031234ca1d4c7430656383402483a90ae2000c02283b51bce0094037873d0c6e4acc73285b90cae15ec39f47438ae2011497680028ae3011c03385711a56011c021832b075201141da80031a960634010806f0e7a18dc3a14571808e010c19583a9008a0ed400183a51a960084037873d0c6e1d0c32b857b0ae2017c7068dbf1ce24ce496d8e6c8e87010c73292b31c190cae022832b0042008c3a18d3d25a251123a1c003046a0cac01287430262034c1f38d2e8e87000c11a815302ae2aa2195c74306560dbc069889511320fbc7414743808a15ec00186570b720cac39fc2f105ce18cc2b9c0d304850cae0238003008a0cac2b8805f0af616e432b804b076a01bc39e923f0c6e18cc317822d1d8236dc3fe8e270dee38aa2b8c57b0b72195c17882e724710cae1da83a90656133c26284bd099615c46c183e71d0515c61f283ef1ae90cae025806f0e7a18dc19583e515450cae025806f0e7a48fc023857106ee017c31b8e21065637422b8c5710af238821d4c003008a15441d48e450af615cca3343a9875225b22b9c045075e38cc00183a91c5e15cc02283b51c6e1cfc6a3802107ca084c7228e4d0cae15ec99c8e508e7f000c11a83a91c5e15cc02580450aa2019c1da815302ae2d741ee80bd040e087c6f1806f04261cfc39e8e4d23d248fc2be923b0a36153c1bb896d08a23b140f485ac8ae70e3c71943a987520e2444880611ada0114001818d1c8a0fa471943a9912201846b68e09009201141da8003102238dc1d4818d1c8a4dec2b98d470ef62d743a148119122018c4084891808a000c9768046902304fc6dd480181a6011a11ac0090076011a022c003112201141c492ae808b224402282351c791fce0c18039003908d61da800302a6055c2ad803b07ba4abc1b680bd040e087c6f98e19004a019c024806f0e7e1cf48f486372476146c2a78801036e3ad46be822d08862c9c1db40459122019c001815302ae011411a801f004a0f746a04235808a34ec1da87f30086018471982351c211fce0228e11009238cc1da856d26f208d66ba823510210116448803b1122000c1ee8d3b1a8622441da815302ae02f41038d3f0fe61dc4950806f009201140698d689a7f000c0ab8153017a087c1da8de31bbe0124037873d0c6e204469f917a9a8734ec44883b50006054c0ab801f004a2d7432783dd017a081c10f8ddf206e496469fcd2f045a2c9a69dc89100ce000c69f8d3b003e009401183dd02a6055c05e821f1b22156c957836d088a0eda6a0c0bd043e3c1a69dcd4100760ed4001815302ae3954025806f0e7e47a41ee80bd040e1fcc69d4d4180760ed46a0873f00de012c02280d31ae135068f48067076a000c2678153098a12f426581570ab60f74957836d017a0edc2218207043e1fcc9358dfd009615ac2a3806f26664a1269fc3b50006054c0ab8e2f00962d74037873f23d234fc1ee803b017934fe1da8003040e087c3f98de296bb054c0ab8b5c9a770f740a98157017a087c0984d33899e054c26284bd0996055c554926a9a5f054c0ab8aa91acd))) (q (ReplayFast.packedGroup 6 0x513e05f8119262908fe185944e810f08fc043540b8066502aa30c55d28c1519e01c94638aae06aaa30c0330355517e8c8918b1d8e0bac760545d83f246dc42287611d81516e2ab8224a8b30c0c07f919ea36f0c2c3aa9195236d3b0619a8ec09b970cb46e551b79ac646dc36e5455865e4ecaa29c755233d51460209354a89f1d548ca919f05063d82a26c5530d31512619c834a8e7320f439c8d78a88b089c111803926e500de01c80370525510e6378cf70d5e338aa20d2df1acd50f619493b29bc718ac6f1543b80120442a1cc319262e1baaa15d22f26c9507e18c9425283b0a5c01e8294a82700c40f453ef854e1d4a9eac4fb066a05a29e0c3190d2613743754b55866a2d52967c63707124b3a9d6d36500660a4a9d4ce4919314e9e9538afea73714dc2d64cbf8bb632fa9ccc379076d2a16091811f15094e3e306937b817e091a9bcc53b0a6a1b1a0d1c1a305314dc6940805f048d4d9e2808706a6b74fcc19a84fb26b54d96149931d03514b7636b92dca6bf13cc379535d8a6a180a153d18b25421b3c19681512322462c5aa82a7017e1e4c0fa8248a6af171c73f42a7865e13ec37882a702d137e636a8df8a3e7136c8f94087810e4d7a05bc4e3062e02da9a3c41f09a14d1617d8344a6731a4c71e53338cfa03bca085329a63a4e9c1494ec789f60cd48c8918b1d8d4c761498561052d4bc60fb92f09cff39fc3b05317852a157470e46f590921bd2702ce0505ed1e0627085f30dd508663c08218a6170ca41a2519da33a0d12980c5850d854bfe35e937ea5e3184c3c252ed8e722122973c33b0e220d2a972c1db218d4b56198833315294b3678181db1e2d3ff63108ffca47315ec91c52a389ee4a8a965c2fd258b03e48cf52c185d60a241115037a06e326295dc3150522087c0b152b186da4e5c01d8220805f0c540cf802ea54f0b0c6374f078d46046478352a18c1a4fca768c33509f63b449f951ed866a47b2942c26b055d49ee8c891ae9d730c2c75c5273a4d60784692526b9a2a079471f525d8d2e0a5292dc05b0255493e2cf8540a487490c2d692398afa1c1a91bc29305d608828b3d1671e3936ee26f8dbaa46b15f4361523188461342092c4f5066a344c0928ed0850f0a1c17b52279e3a07648465215a0da04f47a4402f805e08828f6c1f9048646fc05f860d23da2d528fbd107220618f488251f18712165a8f6d18d27e538461a08e10a3cb13cc6c54da58be236928ebc0bb1f65379e26f8de6a35f13ec914517b87921b728b3cf0f038a3d32853c4db2781426e13680e10525420617f86daa0771af4383503785922bfa7fec5e327013fb6351860d0de93ed60478fb3832608927d5c62d24213846316862b1c213e9e2fb82249f3b1b7c14c4f898be61ba27c3c4f7268d3c1e3788ed1a31a05a2763c6f11fda05a2762c1871c293b069f991e516a93ae636e91b91ac53ad62e393689d6312d49e64ead85c60a4a74cc6d703fa0bda706c0bb1c193a2e3ce8344904f064c2e3867d104d3a1e04792009cff465436e4e6d82aa09b48d04e69861639a48cf40b7820e02da734d1b91ec11e063c087589ccb34bc3b04e61891a335a72ec697052d395608081070039393627c92289c930b046374e45864e2a8c720d193068938f618b92729c6f16e41114e33862a0bac14382209c5f14b498e4e2b85d60b741788dfc9c4f0bac16e829498cb31940908a569c4309bc33d4e1d852a0a5c01e81a89c3317445af4e1584da0072708c315234246d413785408f0b421419887849c1b138c0b14ddf8d76377a704c009006a0e1c1db4e05877a0efc1024e0186821b4c35d86b51bfb46d47d582f69bf309bc17b480f84de0a6a114c22905351dbe407876e9bef0bdc8da81fd0a8137ce0d082249bdf00ec1b646758cea15026f3c10b02c5378e31685409bbf1ad42a04dd783fa4e026e8c32702d5373e31593809113064c44482929b9704946e1c4f502d136fe18a819311120a6a6ddc315021602ec0b14db78b9e1b72114c2eb045136d614382288cff19fc3fd4da9832607ca6d2c315034207e41114da18c46189c2a04d9589c6507a10bc30b042d3646367921492db0ce44b643b58af20ed2109c393042534162af8d049b170ccc9ea4d018aaa34026c3c3ff079d360627a943c9afb13ec9ae4d7986064b326bac315275935b602a935692d307744b44d69809e3e223c7c3510f1d10561a8841484d30604134472583021c926b3c30728751bc627d86f09a270cbc6894d638616057a6aec0571d8135662c1939a9aaf00fc81d4d53839648c23fec0550ff918c62af86309aa301049a24d4f86264fba6a5c4e52825351e1d993009a87010484d4d3f866a46448c58d3e9a834f6490991829a7f13ec37881690d4634f608c84809a77102c2854d338212058a378c3350de134be1858755232a467c9d48f609a5703e468bc30b233d344e27991669a1f13fc19f87029a17135428c4d0586ca138ca0e4d0389f646448c58169054a1bc25b0c4ed0a112d7631391be96b31c447d44b27823e45fa561c4e90a112aa617282d904452a8e27a812102d125b68d7834a91ef13bc367850b242a1fac306919123b202fc0b548a98a12484c3784897867a090a448c3bb0965222617582db0326088a413c315244e0a52408c3150326489c9d647f385ca0b643bfc5f7044d) (q (ReplayFast.packedGroup 6 0x83c91d4f63841e3d8aabfc55f232d55f620585cf1a4d16be2bd865b0b5d1bd631f85b7042a177a166c4fb0666421430f87670de908f61928257068a0b3411e557b8c223642a5cc5f70cc5488619384ef24414bc606392f0a87f0c242e88d269c231b4c708522789de52e23b8c0f91a2e4724ab443b583820ed23a6c6471125146e014820d287e489c3a6851b0ee23d4a913cd69287e1d2c3bb5027a04e3d240a38ef6a04f05240a190269e1f489c0e68f0eaaf305047805577877a0f7aabac1c1219955ce0a09064aae30a7c31b90a8aadf01240e4806ea4c715e4931556d845a3572ab5d453108955a62458ac2aacf13bc28592130de13c3e0e08f0eaacb13f49d55563897e1462845d08b1e1a070478c508b83b207348455561a17207647a4543b802650eaaafc0b3044955760b78110aab70c4c3725559823e0cb499e555789b2058a8cbc4d3093a465aaaac505238e3d8299bc55b0c021b5c99b55539a2e4b7c0b455519af24b7c551554f84b64d12aa6c2ff04b617449e19344aa97194c40a87f0aa930c4c38b8f88aa8f15fc1bf55458bce4e02aa1c5f90d1e1baaaa0c0c7265554fe3868dea90734f743428838aa7b0c0c8cf553b866622a2a9cc8250d61373e1008dce9f0f0ccc7c34d5980c63562a79c2f10086171c16f822691ef0cd447b53c785fe4f1a9d7c315275d2b3e08c8acea9df017c93f427582aa09d29dbd4ef29e52b569148ad4a20f13b49db8508a1c312445ba4fc5852a4e241494fbda1c23ef47f282311f8943868709107218954de18486daaa6b0c1c0af553389da13bc50655318022002405e552fa5be4602a86c5552a192a3627684ef09d22a32a96c7551a5554ae2218296aa5346e43f45527864e2a8aa92c7551ac6023c18a822705d634ba8c4cd2f1ac60bac8c4552384de1a3433d5521a9d616c2a8fc7ed0a1554768ee850aaa3700ec1b44def893632da1eec3dd1bdd5466a82910303ca3c8a114c22906cd545e26384b9089d545618c86eaa76f4edc3f5551389da4f7aa88c0490e9d03960728110aa13060ca84550f89ca1baa935c3291b21431e863926a84db0034136810526c9379e18b8de69ff7106c7fd4135883604d2a6ec26f29b949ce2fa93c0a18f077c9394f179e2e431aa86c03b06d5542e17e815eaa130614111530b85fe4c2aa58c3171caa3b14a584f7b841e08347bd5507a3d60d9490b855f053154160ef81e11e85540e79081cd218554062a98557052953fe2aa836aa9fb464c9a254fb85fa0bec4bc54f9892e12446694229808208a2960c315258153de18c94250dd522a627688a8a9eb0a8c56854f3a12643140e18f229e2f07840ef81c71e2d53c60889364a46309b491846098a621822918c2ef04de48c2a77d4ef1e2a06fc78454ef83aa072484354ed86624cf2a75c18303d153a68f58298a9cf02b400e54e584d60cfc1574ffb84da3feaa34c52d28d1505e277941702cd538e1938344a9c300d41b454df8d2a0a52a6ec68d2121536e248849b195945be3468296887f10fc8b754d98ab61982a6bc299052e0c540d44df7862a37daa6acc85169a359c4de54d3989e372c64954d18eaa359aa67d11b227e0e5479b54cd8ab60d926f7c55b1bdd0afe53382bf1411532e19f86b5290d25ee17e82fb05fe25ea8eed1dd02d14cf6277941702d14b36369826b2679422684481e5039e4b32844d089038207649665089a112073478554c989362b7aa63c55f0d2d08a618a803b007e08a2a62c2eb05ba0a6a863d4c5218e079478854c5839a073c79254b3a966324aa61c497093632a2a60c05f250938568da8e1505ed4386119822f21c1441e11d9106a97f14dc2968696a4bb060c0c3925ca33b0bfc8ce9080a97b125c53f525d8a7e14cc92e4f6d9eda085484954bb89de0c9ca5cc50b23ba05aa15fc2bf14b552de24b8c8aa96b0cc4a3254b38916322aa58c163003a12dc076541989de0c9ca0c50059e46050c80254af852e19c472ed31d1cb952b6248849719a152ae2488c92a953064c84d4ec1a31646440fc833d1d8146ae6b391ab2689529e1948327152952961988aa2a947161423f467986161d548ca8d630dba023c33c4c6586220d2a542ca8518c952862728116a93f1924880549d8a021c1233ac67509a138360a78151128d34ce18d8e0c816b137c18d80b51a65274e07b89d2a8bf0cf4a2f549b84764332a3ad4751869526601e8220a57f05f495f81b4a92f0bfc36e5495883a1342923c585248d524e196833518e53c1e2ae81ea88db14dc2364e19a32a36da65fc33d066a13ec9408f0705612de65bc8cc316fa174c6784b7996f2173c70c4b79997e2de239fc31d0e7d524618e82f6847f08fc3b0548f832e0892927c5a5249d523611085b929171574300548981120f0a30cc4db0c3119e62e3822484ef19e420f8276a8bb0ce4187945ca90f09cc1585485867a47b2a41c33d237d52067a09021026e419213ac6d504ea0bdaa3fd19123163b02a3ed2e303e1274e07d89d2a8f70c146db5459a8b246e49ee5479830607aa05cc1950172089292ac34d24a951de2d48666a81707aca0581f0a8eb0b1464c547383e205e4123503b867e40eaa38c57f0a8151be209842ca8db225c123946b85d64fa292ac05724aa35729fec33d28d61d9c42486f127e61a8c30693fca8d70cd427d8b5502d2) (ReplayFast.packedGroup 6 0x3a8c2e68ed4854b0ba417782af054a1b2e17982e9048a38c470787fd1ccd0a9617982e9048a1b4c3658db91c460a9422e8ba918da184463346cb85461b2c6e98ba9046236f2365c2a308ba31a22e6c6d10da6145c38d43ab8d5e38a41508dd8836f1b543699234836306f40d88389036e1b2c2e6913707560bbc17482af09861b4c26487f588fe1b121d5c389215e562c9c98445075635946e043aba15e1114954838d0b36160417782e9055e1b4c36291970756366c09c8dbc8757561c36886d30fea18dc40185930c761c6c1d547f58fea36e409c8d968feb015c3fa8dbd2566374a223c4470d2d173636581b703620e240de85cd0ffe130c264848727264aa421284451042376409c8db090430b84177829705d20abcac388211b72383c6cb8e25054a11741418bf090430a8c6ae8dd51b1e37042a382830cd620848544d5d8f4e1de43f08d5d08ba359609c8d9e9abb0a8c368813918d62fc435886811b5d1ffe26184c9090e0bbc17482af0ffe396c7078dc11cde0a8422b8c688b9b1b2c0d88389098613242e686cb00ba00cc17984cd05de13240c180d701aa023400e80ed1047158c6ab46cb83620e24365882318af11c47db482385de0ba40d883890d9637b415882f32b16160c12288231c2e38ec75187fd1d41208e365958b0b0606c41c48ded036e0e5c4114b9f97022f8c1278c9a90470bcc174824505de0ac47468e351c263a143fec2a304622ea2365c1b7036206f43fe83890d964e4c239844510451b2e17482ef0d960ac426587fd1047561c1c4803305e60b84177856327260da49548425052e06b49c68823071a3a342cd82611c26368c74482a30cd64d04141882090470b84177829705d20ac47188e0f1cde367c7358e5705460a0c3278bf48d971b2c3fec7fd0fff0e441c68e788ffb396c1cb8e568d970e2436584a90a2e39d2365c3890daa1b4c1c686c100660b84177852d0b02129c71a82611c263a1432292a9088a224c14b82070359166e2a38e888757191476641b783ce06dc72f8e7d01aa0f9c6bf42098dae1b4c62b41b783ce1b5c17982e90da603541218c571cfa35fc1f48eb28363079c0d881b70412397a0dbc1b103ce06f40db86371c3638fc91f86d300ae15e46ae90a924c64acc6b4822d053e373422892b51d6508260f381b12b0a38fa0d8c1b7247e18dc0de82e905de08240d882af0b3615b46a983ab26b21b5426186d30992359402c87fd1bb21ffc6e0847f00ae1b2c95985811ba51ff66e484c309921a8c1519303090206d46e08231252a374a1d5cd530ada1ff46b288231bb20a8c85481b51b8208c41d580991ba5208e36990af1b82015c6ae9263256608b422892b51ba51ff62b693588b370bbc17481b1055e06dc91f86d50da636e42cd95871c1e01543fe83771c5211443658581100f388c1f28e128b3706c46dc82ef05d20abc0de81b70412208c1798d830b0a160c71482451c460a942cd83ab173e08cc4034d83a4ce017436b86d5030615042b08e251b0638a4152866b0d62114422b83850756385a933c5691c52360e857859b8282385a0d8c1b10aca562a0d8c1bd036e082431b86d50da606c42cd8d5326820a7c6e68d830b0a11ec3654d83a47e06f431b92b326820a7c6a984cd0daa130c25d86d30992499c365858101aa360a933c45106ee483606a8d729b9b06f40db863724ce03546c4459b836206f40db8209247e0ba4177859b1c1e0ddc228920d08520ac46e644298dae0bcc17486d30b0210a431c520dab06201a6e6c4cb1b2e383c0de81b704124834402881b247e38a42ba8e1700fa4e4c95484251c4a151c33582830d0d166e17482ef0ffe0ac42cd8d97074e3edc23881471c2d166e02d91de836306c42cd807d1bd9166e0de81b7041218dc2cd480781aa35aa0d8c1bd036e082431b81b10b3703542cd8e0f00a235aa2cdcd5300ae35ca130ce1300ae395a0d8c0d50b3606f40db8209241a201c3c5863705e60ba412181b104c2354c1518d8884c3384c0de864f04c106c60d886d70da635ac1198e2318af160c31c459b80fa0bbc17482b118a9082631b82e905de382c2b6859b0562393c1519267215206d40278e311ade1b4c1d3820918ae187c723459b8c6e48fc2cd8e310fff1614ac5459b8da635748549263045a0a7c22892b51c8e0fbc06a8d6e836f079c0de8183100606dc71f8e0b0ffe393c2b68f951c961b5c2cd92ab0b02391c3218e348fff15b47ca8e4b0b36562c9548e3b1c6a4c0c3218e310b06391a0dbc80303ce06f417482ef241a386cac48e5f00ae06dc35187ff24ce0ac46e6877b0f5a4b1c93141b783ce06f4401920d1c36562472f857900ae3aecac681b70ef61eb493184512b221604ac755919d660f9473e558f8daa1b4c360558d83ce3aec70d86d70da608b41188eb30b0218e2ac5c6d70daa060c2b18540ab13079cac2ce1b0dae0bcc26686d505ea130c17484bb05de060c2b183a7248e150475d82b10b060a8c1228eb304622e7a906c6d70daa060cac285630a82160c9065585ab0a4832ac3c56b0ada383aac2c6d70daa060c2b185410aca1604ac2859b0c9e384aac2d5850b36193c74693031cad5616ac280571f2a561c73c8ea30c9e1d3aac3d2a91d9e1d3c3278e88ab0b396c7ca92a91cd548369068e850c9e166aac1c6371aa6388c1f78e0eab03))))) (q (q (q (ReplayFast.packedGroup 6 0x844468e3f1b7a4934037873d0c6e55b431a4587ab16161c3ff8e3f111b15ec92a47ff83c6562c2c387ff009605f40d886d3111a15ec2c08eaf1c363aec68381c915da01bc39e8637247e42a493186af161922366a2817d0ac606c46a881e30dae1b540c181c907ca3afc7598cb323d617dc56e47ff9a4a15ec6af45878ffe357c2c4836f2b16161c0be81b103c61b4c025924d1a8a357403780211ab6341c4464d5d8e7a55c46ae4d5b87ca356a6a2c3e51c451ffe2c4817d2b1606c40f185810ffe012c9268d451c3e341c57693909a8b1624926804b2b1616040be81e3247a35143a78e4e9a8b078c6a2956ea47b16240f181b115da341c3a7802a9a8b078c9b14aed83c600846a247ffab1616040f18d111a6a163602b874e82fb562c0d885c70ffe4a945768d250c9216340be8d188b1b345469282f305d2160c68886611a5a09140e5858c82fb06c46a885c705e60b8411381e32b161ffc9528aed1a4a19242a28d150aca1b44369836f1a2248f40e585810b2a34d440180b302f92bb60d88d510b8e0bcc1708aeca54b06c46a885c705e60b8411387ff2b16374c2bd923d0166351a40ec3e7103948f668c8d5f87ca34b2572c1cf26051ffe2e38ae5247a1ffa6a2cd551a8a54446af523dab1648f46e985830cc148f60d88d5105e60b84113958b254a167491e52b59c8e072471152a58362354417982e1044e019c1db923d816647aa55fd2ed1f0d1ffe572806703623544103958b0ffe026c55f92a5076e48f2952c57b0afa4a9495a92b307ca38c295ac3e51c1d4ace02481c90ff94a9626184c908fa391c7338ec91d42388c0e4845315e92afe326863f1c7e15ec72347ff95ca019c0d8958b03c616243248545247a0edc2c1858905e60ba4369924d048a2c2455f861f0ffd48f60f181b1218e2b72572c1b115ca48f46a885c705e60b8411380d31b81493603390c6a47b49341d785c7269e493491e93350362514417082ef1b924e5a933c445052d2b9692683af00ce171c0d88d5105e60b84113866124ce193486381b11aa202cc9cb8ae509460ffc57e5267a49a0e8c718925587ca391a926c5c70362354426684bb249a47aa91ec5c70362354426684bb247a493605983dea47b47ac24f9396841308b4104477f85d20bbc2be8e6f0efe383a3ffc5851c461ffc7644fb782923aaa735c1c900924ddcab74e2983c238d26e0c2f305d21b4c121863495d3073c705472783c2391a354c6d70da2522a0bed23f0c6e0d340be90a924c61aa43578727161e17245744cb399662c126d5c6d50da21a5a6c2cadf09462bfa659c59d0a812bb606b8226911b0f9475f467f8c2a183c446867f15d920a60f08e3a8eff0ac40e6923c8d97015c41445b18c26187c65941e3871247ac1c4939303c636140d8803d0aae06a40598d8503620e243bf85b28b3736ac68c8e570732396a0f1cd85071206c417082ef0b661dfca3382971b0a0e240d885570b6215ec2be859b03c60ba4177844305621b2c6d5cdab1a3a0e2c6904dab871e0e4c73c477f8362354417982e10efd36166c2859b03c634946e08e5e9b0b078c2cd874ba49a34741ca8e568b37166c0f18389036235448f582e905e6016412182e10da64e3431a874b1cae35cc1f48e668e970ba417982430da618d43a58d77103b0f946c2474b8da618d41f783e71d09166e1c48e288b1705f492a41e38712078c152858a8b1b08c455f42a5836237520f1c1e30137374c70d81b11aa238fc0e482a4800b1a1c40c881d0e4e1d2c002809a83c70e241cd839d0b1a166c0f181d11c15166eac585831c263a14ac585650b36164c3228e348b37012440186370b35177e2db863d0bbd166e1b78daa8b1b0e2436b84cd05ea130c25d81830a8616349238e1303620ba417793930b36110c15894f51d45162e6e98389036234946a891eb1cd616342a2858b1a5217dc5824e6b8306158c688958b0b0634b426184bb0dae133417a92471a6a374c6928d1d07124e4c212958b0aca06c4a288279072e190c69084431a6219ac343881b100a164c0e58d149b9b34b468882f305d2091468a81cb1b9938a60d8936a9bb319140e5804f1125375602e936a9ba7060c2ab8d8e9b9b08c455b45dd901a19fc2ee4dc9888a54aa6e0c38f1cf936f632786431c8d36c636a86d3260136be3278d1c9b5b34741cb8d209b5738d46a992b31d0a395c04c8d769abb1cf491f926308a21b123fec64111250a96ac585831d66081c0248e3f1126191c73e41b1836207c43fe82a505c2130c17482ef0992060c2ab8d8f2b16167c2be85a10af60ac46ae812f08fa17341a58d9f98aa0b0463e4d5d85de0ba415881830aae363c6ae86cb8d9639ba6aec393071e3a4c2e68e788ffb35740d88d252b16344468a82f305d20bbc2be857b056234d412287fd1a59366e23986c09b1f1b5c36a94709b07158c36a86d11041202e40592a48e93562c2b186d7099a0bd426184bb0306491c2c187491d9218f40154749ab16160c6c18ebf1c4615140248829073a1d2441181431b59360e31e81491d3a208c0a18daa9aff15fc0f84d6580c611c41d1838097832f143078bc09abb06c4a234c6daa564e4a410c4430d2d1ffe02488288e93396c75085832b150a9617782e9055e06c426184c903e206dcac5859f0af615fc24382a51a6a38a46ec8e6f0e92) (ReplayFast.packedGroup 6 0x3e1c8c69084a6b309ac7634f69865213b47b45323a6461fb29a7c3e9220d4cd627f86fea6070cfc3825301866e4dfa972c4ed1b154b1e199957a9f9b3f34a4d9118a56b0ce48df52a5815e088294ec11f12a9499e3868fa8a4c70cd45515259a2ce070c0ee90e49087210c0e981c125c9493619d8700a1fb0c1c96250c7842a083487e4e838e621b7244cc09b0262083c71a489585e6431a2b8c899112a15c4741524785c20bcc04d8220a47f104c07c94090f2d111e2238292a47b0c347d84f67841e3d9a919c32f1b21484e6ae8d78a41b0c9caa751b9815e058a884c70d0e7d43c6aa5850ca18f026c1114ff3860e08440af4e678e1a0c4c7334f9582863fca7c0c2ff1b6d3da617f921e9d930cec72f4e199c321e7275dc26b26c938a618d8e289d670d0c0bb4ead8922048499e4ea18c52091a74ed4d10fd93a261ff850a9cdf472496241b1836204c26e2c33b1b8a0b749734e6ba39235e2733c33b0695397e186834a9caf0cec3888e43861e0d2a71dcead069538a605791b29c3f093c3c2c1f7018e1e121e7c401079d385e0588de69ba713746e6c7170bea4f826e2c6290491370619c8dbd86260d2a10bc1f704a2085a6dcc7170fcd36be27180b102c5368e18f81629b2f0d048df4d85861a4f3a6c1c319052d357e1358337055d35768e4850c9ab702fc0b34d4d8666441a6a4c3291151351690985049a6b031c7f741ab83ce06aa696c4d709fe1c2c28c4d2589fa11f2683c1d7037e437a393c72721d932ce27e847e98db43c484782151ed1314e2a6958096cf135c27e851896130cfca364aed841a3e02406c80d0f112ba695c842c95cb14042684add861a4b9a4adc29104492556277832d2a391ea63d48d16912709ac18a93d6911b54a46b34831a32a28042e39524905f05fc0c087349053095c8fd47998f322802411c30d103b09ac697481b817e36023ffd52d0fd91ff63ab87cf08591ea68dc8a008e9f19f43a4c0ef1cd11cf60478eb88e4f442422e904a8d973de4098820d21f11aa62dc85bd049119fe29685350c09165e15182310369163607d80f712b5121656380f912a90bd6025802516cd0a9618485d10db9098610887fc84274eec22741e3872e0e2c87741b183b6074c87d417d95fe33bc2c78cae8137078c2b1958b013605f473c81b1084a38d41098e7d04c212140a48d1c84c3384c0f08e5704c24c0c4178e8d0b023a12109c09b1c6a05f473c958b03c6374c2be8e571d1a48cc70941b1813605f473c958b09860ba417784c9036239f46e9857d08fa0ac40a081471b8a05246d184cb1a3906c604d817d1cf206c410993a1028e368a109c09b2b1615940f18e89042638a47ca42138136078cac581b128a209e40be8e791d12151c1098e85100a206c343866b1d1a161472b8e13106238d2109c5830b02395c13082a51d1905f6109809b02fa39f2109c1b128a20b8417783af25a231b20bec09b1b063a242a385890136562c2b281b128a2158c6a881e305c21b4436982ef0cfa0a5c41184451cae4e5c925834d218e38d42cb880502fa3a142c08e130d963a320bec5890c1a19142208b070cfe2c2204dc1b128a20b84177809b05ea05f4954926682fb562c0be85810b0a084c04d81b11aa2081c06a881d1ae6383c7338dd91c6105f6ac581b103c6130c264817d0b1a2bdc56f837908f91636109857583c22ba20bec2132b1605f42ba873d02fa1c9c10945758b0615d20bec74f05ea06c404d817d03c6130c25d8adf0e7a0e9c1a9858d0e921aa457386590a320ffc57f474f8362084c0be8e9d1c7620a4327873d160a3a8432c8eaa8e7b114439e809b0e9b0e9c96447499cc6114c015473d81360f941f4920c8b1b399c76484531d4115d60f08e311c9e114c71d42f5a72e084c2c481b11aa20bd46de8441160a2ba40f0821285eb158c04d924b090a084cac581e30b020bd472d8e3b1c2e3a8c327858c85eb130c2b1809b090a492c264958b0b0211f49cb821302fa06c46a881e305d21b4c17782b105ea193c0f08b0515ee2b4458685f70d5e00aa17ace311c162b9472742a58cd615d43d486868427026c17a83b31c7e0ec474b82131cbe562c0f182a51c350bd604d821302fa562c0d88d510082078c17482ef23d60bd47318e5f1c6217dc2bd857d1cce39bc1588e0f0c8e0a8c62942f585e60b8403f8059271a370440e42a5838e4c0c1f28ebb0b023aca109c3a70549026e109958b0ac606c436b84cd05ea130c17484bb05de060c04d8d191ba6491c2c18d251a22161e1588d350546373204dc21303623544103958b0b0e026c72f8e311c1e15ec0ef80490e9a399a2c3c21302fa562c2b281e30362162486385871a0e1cf46a68e311c1e00843278e6b00921d3c1188e6f0b02399a39ed58b03623544103856303c61b5c26682f5098612ec0c192470b0636f439e8e0b1c4649641198d6b027a050c0a48db91b2e385c23894ee8e7b01243a78e4f11263b222c3c1b11aa2081cac58e631c86387c2c187490092224c75f4213ab16161c1098d151b5e191c692857b1a59084e2c3863b02fa562c0f181b10e7a193c32387ff1d663afc95a857d1a0e356c76480210426101c75083af1b0a4e4a3ffd58b0aca078c0d886d30af63abc70d8d071aaa008494e8e6a8e7b012c2c3863b02fa562c0d881e30da6390c7058d071a92)) (q (ReplayFast.packedGroup 6 0x23c8d44aa785fe4f0c1a2442fa57210ba552c1f90485225628086fe906f0b5455148218eaa465468b91a70db5202e18c86e6900f464484247f589fe135c38185cd0e091e36aa09084809300940e180490f1a4d023bfc21b043a0bda3bcc57d0cee15021adc57d06b51d2e27f86348b9b160490e91ca8b6301841c045978b72160c2a045879a8604c22bac2ff04ba538a2b6c41309d2117a290c4fd0a41147627791dd0a0d132e01d83dd06da157c37540858b7602141e142e9861a38ea0f7c3830a6a0f0a0dac1b51fca0f9c89641b587ca0fa47e841ab80ba40e20c6c0330355016617786d305d207bc28e818d00b2132c0da80d50e9506366f682af0319147602c84cb036a147406a856d0aea026c3a580990b0e0e6c0988e351d0a3a342a486451015161e04d858903d60bbc17485868a3b384c1cd80d51a21016626581ef036a162402c809b05e61b5417481eb048614742e685971c1635ac1198e23260a11bc2d845978b121b542cb8d6f0476391c982846f100d165e36a822f0b2e4c1423787788b9b06d42ba8ac08a3b208417782e905620bcc121809b0b1207ac2ba82e1052a2b2c568851d1bc20a04712451d81360bbc170829501360a8c7278e031d9e3624140822f1569132e0da8589013607ac0da857515bd13262768e82888f035c0b143b59622031c50843ab806a0d9a16bd18b1f0d07be0da82d7106e06d42ba858901360b5c0f78ade85af026c0da858903d60ed40da82e905de0abc04d858903d615d426186d309920eac24082d7161a2b4457b86af1d460e5c74643b580b64c9a1d5c4c30da613246d887f485af1b4c57082e905de0abc56684c3099212041d58ada8447088c16b8b250b9e2cb216bc5db0ba2306a111cc1f1662174c61e41b5876a016404d86d705e61b5417086d1112a111ca2681b50b9a19741118aab0a3a1dfc16b84cb25a220b2265c09b05e60b841118ac5154a132c1c78aa7041e4bec6f44aa7a5f6398a28ec09b1bca2a9c68a8e3503b21472555d4eb249d1476562838f25f638c216bc77f0136343428e82d71a611dfe04d81d303be34320dac1b500b1166e0ba871a836b155404d86d70daa06d2223c09b0dae1b5417082ef052a540422381b59556363c2a085670afa166c2cf81b50efe3462555c5392a412a9e04d8de50502392a416c09b105a37fc1418d92905b0a0441646038aa2180a44ac895076922662aa92ea912b035c2aa84cd05e60b8404d822100b21b5c25d86d11a8e0f7c301c65d0c050ed604d81eb013637d471f81d305c20bbc44a8fc50769225604d8df5050209fc75b93891b4d0ed671f809b1bea0ed4552820f041a35549578eae90431b54368855f104120de6d6839b073a39e2403ce3f1c6a0e3471847799aee0e346b945b19c36383c1c68e128b2f133426184bb099208bca2b451d813634341078d288997226474043b581360bcc1708221255e2252104c20917a6183c5ec42098c3e184c67441b78b622f020dac4c9098611f404d82f305c20ba42d9865b0cba091411181b7036a201a0dbd2551c6906d60da81b7041208c455d83711579082604d8dfb041e3afa0dbc09b037e09346f881311c06114c1c58bbe836b026c0da81bf1be237ec701845304622c620dacaa706e22aaa02cc0591a7206dc75e8209076a39d46f681b4876b026c703854903b200941ca92890292201475591e90769082676a81b70412016404d8e071a72076471681ef29e906de02c8d391f6e082426581b71da9132e3bc820901360b84177844709950ed61da819084130a7c04d8e0700b234e40ec802505d21b4c1778e2d05620abc6f68e7521521dd48f4938302923b4c75583b508e6064497185491d7906d609e8ddc80b3026c70382f309860ba417784c91ca6074c0da805900ba016c6c682431c5a39d46ee82af045e0a842cb8ed5090e11745d141b5836a08243bc851d0daa0ba436982ef05620abc2be8d9a888f026c36a82e10da20bbc22347798136381c36a86d104f20a04a268ed28a3b08240da809b05c21b5436882ef0a3a111e2a98447289914760db8ed501360b8417784cb852a38b4214c2a317ed08260da8209076b026c70386d104f20a0413f8ed320ee36ca104c1b525523af40da8209215e39d404d82e105de0a54608838d1d25082676a809b1c0e394c0e982e905de38b40f582b129e906d67168eab0136381c0da8ddd041239d491a83b484130ba417782af1b623774755809b1c0e394c0e984c309923b542408457106e07ac56741b58136381c72981d305d20bbc0da87750ef247a43f082091bda3b541588577054610a40f58ad08853026c703883708a21ac428e8f5301ae3582104ce75099610a476683ef041148d61c58e928b2f026c36a86d3156e48d40f544cb9d56130c17482ef09920ac423e84cb028e36ca0dac09b1c0e074c0da8e750af235a4104c0d51b1906d604d8e0703a637b476a85770546165c0da82091d99519e07c815aa88f07e444b833d05ee4a04021805f0b8e512c1114037867a07e413591a31cda055ca798037003a5304121540986764d9a37ec6fd0d814f5e17582dd05254d560208d5126d24d5229ec1d7041a14f2054c0a329cd027e054809e8b1b2b2c1628ad6890b16342425297801a4a5a9ddd4cb1bc54e464ba85d313c94dde4f4918f13c94dae0779180a6c7) (q (ReplayFast.packedGroup 6 0x54a1b488f802a5092340c01523b5150600a93d28a7300549dc4533802a4d2a0c2c0152555060e00a9224825700542a0401d802a0072029c77f0351006602992da802b14e429980150306210c0de812b0b5a197400a818503060b2416388e9118e461c00c41d38c3e1e12095c015030604ac0e381d3211908d60e381d31e0504ae6b58015846a04ac00a8176846b223c0c182351d1904ae447812b030a060c4314015911e04ac00a86811a1100560ba801511d13a360c28183264200620e1d40d1d1a438c0e18f4a9d1b07740e28f189d0b0c6434e4acd959a47ea00ac17100293a0e2038e81818e52ea69ac6131a6939d617384c50e09398e04083009ca7070487241d1a4b2459c84681d12179393e26984a30a31392e10a81309c7f462c8c884fb02d24f143784e3b882e12742404e3189c21baa716c27127ed38ae29d86049c4b14b41b4428598a6083c142476f863e543a37ac5530aa21b8a2a6c3c90a9a063c3b786f49c470c9caa64e1b82aa4f4ca79401b803635e2709c7531c1f04e48cf4e0b867a2a92703c2fd243d380e17f8761232246543cd87eb292e0d14326850a9bff02bc6f34dfb8282051ca97917e9beb431c7b540bb817634cc6f8c5ff0f0e4e841124de9867e51aa2b6c48b0ad91dfe04d877e9ae71c546b945df8a8a177a6f2c2e32621228612892f08ef3134c45044b98e1212e20c3c1870ef1148624e85209a330d0468c4de1866e47fa6d6c4e12a850f5e1728dac810b0f5c042418d8aae06326ebc5eb1bad343604d8d0c845353341144db385da48c26d8c5511e0d003e007941e98cb0cdc6324dad85e638aa6d5c50124222b3c55d4da78a022aec3814da58a02368e189833b15853586139867a95871c345619266925f1c247c447f58e161fd2495c31d0bfe4df2340c31d0d01234e0598fa6906b20d47f7822f21d122d6368949090fb0d0417b486386364a92398cb5504664fca180c029060248ea341c61322311a062fa95088a7f1fb469d452b8c223b42166c6830d0214aa00dc7550fda2ad200ac01502560b244474015925600544318533001e006c29f82cd12561cc443146998cfa21f2166c699021e465c1664731862a368a00ac92f0036005409683430e62358445a47318036005409694e511a50b3639882cd1cd1368e0c381831b130a543a78292925f14e429f86c1125e234a6bbc23f02d124be6bb82b4917b13fc45e48dd89fe500a45ec70f1a1522de277922891632d549c793f2914313f424e851890fb03bc8cb423b847608cc861485b892e142242ac3172aad0b3642a885b117904ae00c88a111ba23a408c94eb002a03540c2801b030e04b4095889710fa0ac435182cc90fb0cfc43e88b7049e22c245bc92f064622da46ec8dd1b1223a26cdc4e51b45362615a88d291bb53ac06a81850d46237444b8d61059b1af4497887d059a22c246ec8e911a70b0446e48b7a9fa4f5245ac8b7116a0b1446948b989de0c24abe40198306006416c88b9030e0a4c07782950cfa14cc29f8d890d2e042c4958e6910c5342629994eb28f214e46844d899172060c00c82d9030e0a4c14a8693001e006caae4d6b830655d484c4d0980fa16aa48acfb91f960aa47cb48b980320cdc46e82bd118d09360c5824d213120d63068fcd046608c47e0482d83ee20d2188d27b0ea502f621a92d88033006405e801b001e05bc08785330a7e1b4434c882d118d02f600c82e10da2061c0c182950526113492e4019801e061400a818700320c441898d6b05ee12f402180470b8e02f43759549117224540c18d0903da223a45cc5390a6616b49c3807d29d50c4645088b9062224560c28015030e2d4c17b4311869222e418880d7030624547b38f71122b060c10a82112131232e46582150422425a465cf65041e3dba45cc8cb29d6223c18688b891970d2c0c2818706920bdc0c18d091b111cc639888c68623010c18891b49187421c0e590b486230c3418888b9858e231a398c68512290c466c4888f06220c34431892b0e6221be39c8a008e63232c03e8175117221bc461849b09de1cc45004d9381ee363681782811ffd36260c181e9111d216e07b885a9aef005400d812c90ab03e407d88549ae7135c68585f3279935be12e9184916f0af416088b69ad7054c368831f2369358629c853f030e0abc15a833f0d81130639091ca8973178425c8705096a13048e582dd0b8912e616c82e5239612e42e24d559bbe482269cc6b9112934c620083f69a3318a4383459b82aa055c00e8801286115ce19c81f90b3615cca794d159a2a3bec0a18ff09a2b04e409e8eee8b3734c468c8339061a0d2c2cd8d15043e3e7268ac3390b3634c468a91a103f2461c96093c1034200e43c3836c8b3707e46aa918703420ce41228e11061a34e42cd834a9aab34c40598d191a62087c14c85591a720ce430080d30d5134e6698833903f20c346fc8d15236a36946d080d323b134c668a8339234207e41868221033e34c476280cb048534c619c80cd154934660fc8d15061a0ce468c8e3329e60bda68cc33903f215ca68ac30d05de026c1498295089a0c3468a82ef013636ac14a4d1585de026c2af82949a2309ac9404c3d8d9a1e425e0c325049e46aa5dfc75525952b864038752959f0804aa24acda3264212561c5cd0e052aee35c86b30a812ad62488ac29557) (ReplayFast.packedGroup 6 0xe7c3de84ff0e1e136428c43fd8932124c48743f387fa0fca1e5c39f09fe1c3c3de84d30a310e7e4988409124e10ac3de839f0e2a1f9c46b890487430bfc1a783510d9e05443ca883d0db60ca43c887610a4e147c55182c51f4e4bf4343439f88121c4c1a8834d069e0e8447c892910f21b3c19484f702a20ff447187970f62050409e839e87431c4c1a8834f07422404441893302a20c9c27c81710d9a0ff41f988910f8e21a4459875d0f6e359c6bc8d6307963ad445143a18e261b3c19488af0ea613dc1d0887311c605c442c83cd827246021d0c3fd09ee22bc3d987b10ea60d3c1e583cd0b8e023c0b883a1029e054442643a18d9e0d441a787950f2221243b083a1109a359c1628f8710d621c49b4886c87432d5405f834d27e6183433080d90b12019c1d048af8d9e0d441a788d90d9e0d441a784f702e21e5c0a7884c90cf124c48e485d8b0a0a7242ac36706ca00249b6442b88561b3c194886710aa21dc27d815106a20d3c0b8885d0f2e238c3a9813b230121560b88713115e13ec42a849910b122be24c887290ab0bf40a786cf06a20d3c3cb8753258910ae48c8883085621a4457871309322402215c9190e26240424c815112321024494871312020d441a788bf12661b3427c83fd0f2e1ecc3e583cd085610b4047868501de215446748bf8e261c5418f8d051a952206192832710d91ef63de8489123a226c43f486191de213242bc91f113622023dec49d091210243de817110c11ef624e87bd122e22fc42b817110d1215e3878deb02e2215a45fc489115d218645f886091b3054427d87968f7b1ef443f47c98f9210b245fc8af12211ef63de848910cf05c43eac8d910c91ef624e87d4881305c443f83c510ce219420484890e2622bc44d88f3093a23d2204c87f078a219c204851709f21ef244dc4f51ed64864a9347bd90ca21fc17e832702a20d441a6834f1d221e443e3879d0f7a1edc1a288bf07e1215e160885690eb10041f843f3818e0fca433c87511e2384c433889b1a5a21a244dc63b1135384e4968d2d09f2384c36789309d6b023c75a88ce9c270bf4193815106a20d3c3cb8e1311c523c60a8887506a20d3c48584f91a5a2434367879510924f6243ac71310ea1c4c7b385cf0d9a0bfc4788f71864e05441a8834d069e13e420287950f221e843de83450c820fc27b3c15106a20d3c490c4f9278d21d61a7887310ea213420487988e271c4c43f4905858a21c2477c8af10ed236648b88af86a21f6e07c87fd25951c4e38987db1a5a22ba1f9c34d069e13e41f9816a915f24c43ed8713115e235e26b851909fa1f5245fc34f0c82191c1e548af8e261c5427d86cf02a20d441a787911f3a249a3dfc7bf2879226e27d834d069e218420093d90f7f183c3df485f8e6e0fc23eac91d09f60cd4367812111c51c4e46b889b0e261f6c496817309a6146427f89210242139c36688e3064e3e5a0b9c6cd02a20d441a781730faa243c42f8d2b0ea613e43cb47d5922e13d40a88351069e123461e87d482e71b3426c81730a32139c27f892111de048419388e29137235c49686cd02a20d441a784fb1f96048444d890f0f2e1d4c6958f709137235c7e5811f0242236427d87130fb624b40a884d30a323d9c4578f71098a130c3668351069e1e5c3a98d7906a622fc48291a31ace226a7e5c4fb125a1b3419a88e292070d4c48448d78e261f6c27e851909b213543bc892d09f21b340a88351069e1e5c259875310661da491488d71bd63f2c42e891912060c2c68b8d6327aa04ec8bd91489f971b341a8834f0f2e1d4c695886491af215c69588d691c705441a8834f09661da40b44713925a13e43898fcb0d9a05441a8834f06161e5c3c8875310661d8468b8d790db648a433e88e302724f540b4832711dd238e077813927aa233c6c288e28e271b340a88351069e3f2c389832709f21e5c3c887530ec2345c09c81688e271c4c47547d58faa3daa7e5c17110c93ede2e391c49f4f0c9c2938523108a1d84378930902d13e7642293d89f2f05d44774f7b8b9e28023ccc5cf0f313dbe03e8da8906f03e421647db89423dbc48e848909ea3dac3ed876902a220dc7834f7182e2217a7b7c4a109f21f54244891d1ed70d441a6812108bd3d9e1a781511ece13e41a88c3c9ecf1d848424f65861a49827a9c5850355012615480489a0f0584a4c81149187341c4614731a322462c3984d8384d6360a783c34f06a21e42693c30b1a4d3c0e2f3812a9073125c9ee8839107a12b43dc885a9dd70af41608c089dab135c3754df59ef637d2769cc3519ae1a1467a4ecf81620c7c27285f30f023ac41ef8d95098e506c766c3a3090d3b0e30f8d909abb34ac24b8d5c9d7f17dc8e24ac386760c4c2708ac29d7b3ca40e690cc9d6f07fc0464aa7828e3baa0d9c5cf154d013e117804f03653aae33d9091096e131c1ef93969c3715240eb8592802b005470d4ac3802a2b0a6d1c0151b45369600a8da49b4f00546d34dab802a36aa6aac0151aa9165e00a85969577005455d45cd802a17323fac0150fe900de00a8036813f005404f40a9802a02a2751c01527753a4e00a8ec29b1f00546c74e8d802a53da72ac015296119d600a86749bc7005472a4ddf802a52826d0c0151bc535ae00a8dde822f005408b45e5802a1792684c0151b4123a600a9426918f)))) (q (q (ReplayFast.packedGroup 6 0x1faa485c3351c7d24260a981f91a0e038c45a4905892e333a481d4ad19c5240617d921e91ff09c400e48fd8bf617a409548f98efe0a5247ac53121610b361668bd291e323c461748f393ba0a944b948f18d0a3342477c4e7151a23b638893f88e5b1cb43ef48eb8a16471c3f448e58eaa4622471c75f210923861628c2e903f1a1c40f87dc91bf1b5490147e18d621f843ee42cd9f0e33a2000c0010599177600085dc91b3000495f472f80021cba003c001000d1f7e00087de8ff700043fd47dd80021f72396c0010e59235e1608c6891ab225c06a81f0919f233454448bf89f222fa466d08517a9232607b80f9184122fe196811f117703e4aa948b3a27e45042a88698915f0d4c25448ad96ea223465e48ab86a612a4a8b48a3860a55f244dcc2d1af22772448c9af1af22fc2441c1190d464c045c84881823e31a243fd45f0fd521b62728dcc90c313e430980c7210a466c6984859862a064c1358d888eb70ca412b875b1b15215e194879585f63e1c127875a8ed30ffc389c61f24d51786203860f24d51736203943e8a530134060851f8eaa465428f45278662101c292c0c7244d148e193824f29fa421228fc0010616345c0af8db701ba009c91544b39a5e0d3a247c75310663fcc50043519d3a34ea1a7c761108a1bc49ea82cf8d4604649804173866e4d6208bc7530fd620cc6b1917b0a15000643f85e110c213bc08b82cf0002216428486cd05aa1fac3f6933d23221d5408c817311da04846bc9229123e2334470834d8d7a4c02000c857022e0004366892c8003045c2f0814f069e0d4443084ef0f2a20f41a680010cfa3d84496434d90c213bc08b80ef0e2624b2000c5e110c213bc1a78351029e12cc3b4811700020bf4181830b11da23346c2922911c1000624485e1029e0d3c1a8886109de1e5441e81170002171c500834d12160d4c39488ff082e123c48f434d8bc2053c43084ef1e0e00163f68e888003178443084ef069e0d440a784b30eba057c04784892a2e3c1c3f68795107a109408b920100022804744890a8003178443084ef069e0d440a784b30eba057c78387ed0a16045c1e4890b00022394002832d11aa36146bc88ba800b178443084ef069e0d440a784b30eba467c09d88e2800317840a7834f06a221842778795107a3d8478387ed0a1612cc3ae815f0792467c39d85290a4e0004291851f0a4a0014a7142cf822e218427788810bc2053c1a8834f12661b34185871309661e54783885901de1d7441e87ed0912057c7b086dd0a16023c8bd867d02ba171c48690a71231045e43084ef0bc2045c42c850905aa0b3c3f6933d0eaa383a08bc86d069a105c26e84891122220c280889b0ab6228c37386890b9a225469c81168b9b17342cb847c9147140416c82df0e0a50d46d3489b8a02105c26e86d10dc6472c34782d905be369ca19870482e70d0c2f0815902e605da1a6c34d112317840ac81731d6623ac3868882869b21840b9834d10ae21647548e73074612aa441c8811261215e42b886090db220c43688609107218442c82d51d5a2472440c86109da17841a8834f285e1fb4367814f1f5e126c42b88fd1d12240a002c2831fe6001243cc5a30ccd060e26e81830dc51c4e2f0814f06a20d3c389487786261c343734873883a388208bc6d30e0a39d416c811709a216ec8e544b98c4212e2438c6bd1a3117862f0886090cb0c6c8dc47bf83fa07ec88a45e190ca1efc42b85e0909b1bdc2e647bf8bc21efc426849b11fa0d4c48484ed0d9e3a241a8834f0fd61e5c0a8887e90db124448e484d89be12444968931123a1eec6d2884d1191219e08c93aa90af125c48b47bf8bc221fc366815109de3c1c3b087bf028245fa426c2c511d517862f088610d9e216443f47c78e2e48f23ddc86727824abc6f345e190c2219442687c7125a24c42728da511d6178448b887f064e13bc1a8933d0a121fb43e6813908591786432887f0bc2249c27285011b4a23ac27782c111be1af481d860d10da0464956849f11fa10343dd885690db13bc8bf87650e6e215a435c33f25fd178638493e51a9617840c188698c4a34e2433c4e5082e1a4c085849f089d1f1e3e3891c909b2184426887e90c305cc49143fb87f6466c0b5485986a20d3c0a884ef1f5d215e1a6834f080e0fc2426c4ef10991eee3dd850c909b05441a783510d9a3eba3ecc44d0f0d1f1e3e3887e8fab13746d147c7913621943dfc16f11d51ef6314948282e705cc0ba88ea8f674fcc1f48b548f630ef40954713a48a345a34cd2390b5513de8ca87551a2e1a647b044d98fb20fea204c7150fcd0ff627e8e3a87e709ac65f43a184ae0d120b9c1730e2623f448483a112620fcc69688bd10fe24b449382ff0d9a05441a8834f1ee224821d0c3a107e7122438988fd02e2145c43f84090ef21f521d0c1730e2623f443f817110ca10241d084fd07fa0fcc493442b8d261e1a204c91d10ce226a1d0c4fb02a21b3c1a8834f0f2e0e843a992ca87e710141f943fd921224b438a8d0a87e713dc1a6834f0f7d05ce2048173124d0e7e1bf83810a5a00241b4417382e20e7c27f870f27f222040b9877907fa0fcc24c87d487e722b41f9887687fb1c4c4798873115621641e5cae1259505ce1cf870f0e260f2c215817307fa23cc24688f482e71ef41cf8d2d0dda21840b988568857) (q (ReplayFast.packedGroup 6 0x43fc86d822f1fb90a2651a9559174d092e1ff83cd0a021f54125870d0a0612aca61914884970f34280870d06761c0c3598fa90b024c8c280870d06761c0c3598da5097a3ea42c087d506261b4412592f30a5e1704aad869d05ee0a2414582e8a647369c47488788abb04e499140538aba014a6d3c7111b4d0fde1ff83f6a15319348544287851a0a1a5f8c31517e14b8e18a93da8b9b13ac2e64f65866e3d928eac2fb25ad1bf62c086fc9edf0c748ea4e81867a47fa2eec54b0bb9166e173859a806f0c5401b451b837e146a6efc325064e28b2412c0ef26c91f960699264879b20943f283cd1907100c65347e5904a1f941e6917d14ea2f2484291910f3649ec16482c5183a2d8c57385a91edd28e606394648dcb1c2425c8319100e223c25b86e50bda23a455d8e20904b0ffc1e648078632223c37347e5879a0ffc642472d880e0ffc641471389de141c358c8070fd517662b786cf0f6a05441dd86150f2219bc3588825277a17643fd43cda64e1c4c6ef872d079a1f941628bc9172e13bc51c8be911d62c7251cc4ef0a161fb48ca80af17d2525c2e382c91f662b023f2ca2d147628e4276850b11d61fb45079195015e525c16285c7144e0b247d989f8879b28dc27783270a161fac3f691910eaa05a41e6898e8e5b377c38982c5172e1c4c5e4934d0f761cb438984ef0a161fb43e687b5179e125c3f2472d8e2628da04acf610cd6358c5008095012617242ea872c8fcb4ef43f285c7011e1dbc6cd867d01de10ca389d2e30e263a02413c82714113a0697193271d022a7a4adc91d015e256c6cd53279bbe4c9c27783272682142c3f5919102d2046459382c5175221ac5cb53419bbe3a049934d398582316a413c2ff0fda4654a4b86db104e247a44ac4b90e12225469c949ca64f377c97e86bd067e47fc48f532184ae2a5a984c1fb03fa0f0a97ec2c114b549a662887e91669377e9718bb89a7334e416c8ddf02ed041e0a9833f0d7a4b34083810124d204a49bf52e389d64b8c28552f1927e35e451f52e38fd646448428a66a5b727cc5c4888d19994afe7ef92b9a1ba08bc88052ab892e275a952c2c1167d4a261608c74a4f70c9412793448fbf0b044db478f8f1e1f7a938c3190d221b92935c5c72779499e2e992669d870ccc7614d459a8a3e1a933c2510ca52ebe5dd8b15175e13ac47552659bc6366a01cc1ad007a00e46cd52338c1e48ca472d19511c949762bf847ca4b30c3c1358f651d3249a40948b9126fd00be019803127ae00ba83bc30b2af93af675e81df20ed495601a836c91cb4ec4472524f8c223532707ce370c6523f609588fd1c1d405e7cd9049045e410a024c577009137668018f8b202e40046ec901a9b4f18846d34fcd8c96455241ac8351f994916621921313e548ee24d8bc2a47346e42d643f789d60fda14dc559053548d65658d7912c5369e19d8da6a463125c65d4fc79f4a3f1c0e28fb89c6f07f471b522b8a0650b423e811909121472912d2291751092e31a87a30495445628086f7090d1b8637085e92229487602f91e0a433051c77752098d7a3782572c6d315c9480e24b8c5ea3bb2c2c4b18d2b15dd2ade4fc88b7156d476e24b8aeea38f1544a2d51b986f215f42415193a5e6464a861c1cf218540ee280903aa36b10741ec51a7811250528d0c13d20b9466e0fd808ca327383c319518980b601749d551678a0207c491c8e90a2a30bac0fe82b321d31adc09550e5883a4392873c37b00c938b611390390c0109de09c8f8a832f049c71640ed844a089c0c9819705d649a413b80ec9aff35fc74850e58d6e3582748c1f11d2207a2866cc792ab22a72862d283089d275624b89d49187230c84990c5038a440a848d50303be4242729c559214d076e72981cf03b64232729ce532179431e9c2847ca00b1d7c5004aa7a00a05245534fa38a5a3e8a858d0b124e142fe19c81f9061e471481c86a90c0142c6854914b0c8a4542854c6410c9645323ebc1550fad429e8738224a133064c71391a8a123071c7895087a02a3cdc09b905ca0ef071c78e5039844e1574110502f91be17f213bc41d04ee3a6409547ff8ffe216a7ffc035076d3ff628093f89c2314042f485fb1c222aec9084fef8252049c4944fcba53248ba7d3c1fd1ff9222618a88889f3b4bb4a894f978b0a15f41db422986ca157c1144f7195762252775c6f71dd53dae20b847d00c64ab27b3c67d10213c1e2708e8c9dd7375c55d4eb5a38e460a754cda11b553a7635e82b490e314044384e918aae16aa739c49b242538ee01a91ac9c2705549a349299252029c00e42a18542435a707c1fd044d21f636981f910f9373670882449b4716fca444d319a62368a6dace990785368e7758c4e9b17246453f4d319dd634c26c4c129024e0072698c2c517ed34161608c789a0730246508685191532fe1948d030fd5308618d815305ee3a640fc863897e30bac6da45fd8bfa17ac0954929925200725c8c6bf0d6e4992143c09b050d24ce16082c517f520e607d8838926307bc268492da86a375a494d269250d19ee20e867a924f005c20f91149247125c66f4921858a310a48fc2c514991b0e1e1853b0a6a1b0a48ecd4b0ede17d439049198d0a293248bc221044a154485f49119af230ba487c1932352089436f8e268e5735ac39541158026002408a490d9d8e) (ReplayFast.packedGroup 6 0x4f545aa804d066a441c454856f0fda46543aa95590236229c04a8980851705bc14545c3aab22eaa145c50d0fd646449ea8b55009a0cd488388a90ade1fb48ca8755131e214c08d8095044509a61e680ed0e2209a491d8def09da142c3f5828b0b1f126c536428b866638fa134c28b079a03b4134871105ae2a7a13ec30b1c1d09a6389828a81bb14343f687550fd60c2c68b95550f260374335827d04d1127e9ac894f11ca2a82145c3cd01da1c440b78beb146e14343f687eb079a0cdc1258ec704d608ee4c781b7044647ac33c4223a4262e620dbc50d0fda1d5424f40ed879a03b41118489298648ec0db85011f5237ac11d886701324afa111c3cd051614040768fa90c1a0cec0b782230496163c1a542f58a920e5417a458f8a1a1fb48ca830d061e08a43f8865485170f3412580ed02de0a2c111850d0fd64644842850d0fda46543aa82292ab20c3434e898111ca2eaa145c50d0fda46549a3894f15423dec54d42238a1a1fb43aa87eb079a0cdc6f58fb118ca48f416d830f03463b1c92241a3a5724d62076c24b0a061c6c07684892986068ca6482230516046411d428b8a024ab49d591372121088e20b85010d7a40ec7b58222834703b412581a28477126c536895518a9068e281871b0a021224a6183cd2476068c37b8f6b082e088e859847c83471c6c19d916701aa052e145823b1f8608c47dd40ed879a05bc0d180ed0446092c1e685030e36105c2c785b30a1a052c2e181b1212200cc94f807f00ba44522e1c7ed232a1fac8c890850871163e281871b0dee183428687ed232a0cec90482290a1a1fb48ca82b504560ac408c8129024e0b6ca76865508721504110909128c2089a21cca0b126a3dec50341a381da16cc28687ed0eaa1fac8c881a3246a210c78b946121624c9a0d1c58f0a06092c38d83cd0676140438386b90d6603b481d85b3044614343f6919500b20c34452929108e6170c06a80d7202e068c03f80110ca2081c21c81391bb110e6a798e331b6a10e2328c50d0fda1d5430390b1271e38820d1c02f006606c40d145c39ff6016484881a30b86034ca79865105d64c246fb843926391946a798221050e34522e1c0d900ca15020d1c60721622abc3f48b06821b1a5408681a28b1f140c125871b01da40ec0a5c5b30a1a1fac8c88289156e052c87d8277838e43620a5c58f178503b61e68223082e140c125871b00b2170c07682770a061c6c37b850d0fde1d443f69195067614046bf9115245604648b38b1100ce38dc0a58283149910fe115822684ef1bdc20b833b0a020c346bf843e81db140c125871b079a0cec28087070b86229423986b92076088c02c8e9100e20d2406a80d70516405c023865101da36c430085bb087208ec13b40ed808e089c076930908711946303850d0fda1d543f591910ca2162485890851c41170e1e68223082e14343f691950a06092c38d833b0a020164114830d1afe22cc37b843fa22a11f4904916700e2035c92d91df23c2011c00b92e3052e0bdc21f85c3040922ce1e6850304961c6c19d850d0fda4654114830d0446140438386b9116611cc7fd8e91207614343f6875500e22e3c34e9559146d22ce45990f89aff35fc03891372166502271bcf610db6383e182893a8fe314343f888152ab231d49338b3e971f064c2a08fb31ca64262459c5012076450c14486410c8a22ca588ca4f2426253232ac50d0fe220543f687551c42499c5089213126d03b6a798225032a03b2328c50d0fe220543f687550ca2388448b865504a2288248bc5cf0ba6288a328c50d0fe22054198955928ca31d448b86510466195248bc5cf0ba62d0234ec9811ace2c4a114c98f24262e647bd8b948447092c11185b30a0612ac28687ed0eaa44fc87c81e123b9088e1e68503095614343f591910496088c18782290d3a182c0899145202a0a0c8428a4c914b43e48a1823121ad1a760c9869d1c6e383c29694bf0c02204234ec69d03d6034c48b42298a0612ac1148113131e405407c9213171d088e28184ab0496541c30581130c0e45048a290150506088a24fd2131ace2c42125c3ff093e2294125926b9bde3b0c91d48a587fe229216bc50d05ae1faa452c3cd2706127c28687ed0f6a1c5c18993b109ba49ac8e5485390a6484c45253b18a0612ac8a4538faab231d20dbd23b1bde0ccc6c8849b036d1dfe14a85c700861dfa915c33124554e1e4db8d6716850b3e28687eb231646444c68a350512484c9ea86f1059e2e529c1c24b07fe4c8a9bed085129d4db62ce8664a6b328946b3894ea68f28dc9638a96a57313b428587ed0eaa38849638a0f06a224e2710ca1f1ace252258fcbe714762c7c4c984ef06a1127e1ff849e945f223c710449f84960f349a3932302de127c24b84eb0a161fac3f691910eaa28bc16b8bcf131e1f9c6bc8b96945f2fac8428a9e893f0f340b7824b0a1a45243f587ed093e462c3aa92b9145e18341d78664945f441c9f982cb066624e49628a2ea57314343f591d102de44049a592b9046243729a5c2e9132648f49098b9aa5734ae41fb534784960f3438b932389d6142c3f5919123164c9c9919347146e4fcc5f55347a58e218454f5341931a187c4f75327952e42145f153238c262eb486dcd4117d53f762758e88975b183c51d469da28643e41198fd885d32eb4aac8a3a8517))) (q (ReplayFast.packedGroup 6 0x22c25b2c0dd26992cf67608752964b359c5c041a1863a0d040fc8b25097a010c2e391870dd609140d0868b1b412c961a081f91c22461c0d08dcc8d4329a4a038a148b1b163416386a081bb05bc06e4b17a8aa27f2583ca210ba6361a55bc4971849062e504818b14412abe24b8cdc94f31fac3f691910eaa48a46bc8d67164128b66bc8d671661228e3aa88b290f31fac3f691910eaa48a49c3475189de21e41ff850685d335e46b38b2e81bb037404a88a305d2252c3a884eb14591d4653c8a9d0ea22a7a53cca79152e296c205923294f313b400a8a2d952e0d44510471395320d44511401586720c3c0fc8573153a382c06580cd002a22d4138801d0a8208840ca8a4d058e2822174c8a301ba0ba43898a2d13e254fc4f9400f8252049c0074a2d93d626cc205929c8e2713bc451809512fe1fac8c8922928be350463a42e99146037404a8a2d05d22adc55784ef0e2629e428087d51ace0b5caac8b3e956f13bc557953f156d003e007801c956f2e241a88cfc955f13bc29fcb8706a233ea174c09505d214fc557811f22fa2552557cc7b0ea31c343a84a7989de1d4c3aa91910fda48a469d8c748a7f025429f8573188114fe2778d790eaa14fc67d42e983f20c3c19c857314f254fc70580bf0196033400a88b504e200742a08221048a06543068aaf187e0ba48c14aaf858e2c3253cc4ef19f631047358d3a945b13bc19c897f0fd61fb48c8918b28fe1d5491493d50de207e46bc8d6702321a8c51693011a822cf2516cd41165925fe2778e889147228c4a588a3012a037c4f984ef11460374744809509de0ce43f5919128fe48a416e897f117226d24bfc87f0129228e04a80df11462a7c27688a51d121fb43aa8d67144122ce6bc8d67142122962768e890fda1d546bc85731499228e04a80df01ba13bc45188a51d121fac3f691910eaa48a49c38d6710da1f1c5c548a5812a037406f88a309de0ce4459919128fe229491482dd1d121fb43aa8d67168222e638b9448916713bc453c7eb1d112296a2f8094914713bc19c81f91d121faca3f88798fda1d546bc88790ae619b243cc8790ae6311243cce0b01a63dba08bc30b022d21b66bc8d671665219e08f832d1aed19b63f587ed23221d549148d7917f5037604a866d01ba219c43689eb129622e44bc486d911a214c2778a2090cf1b4c18781f909d645f428587eb0fda46448db89eb1296173c45192290086268c7b289b290a72234185957d170119b604a80dd01bf140447640dd812a0ce4228885325b613b41ff80dd11d635744bc40dd89da1b341dd83ff1d1223ac3f587ed12f228848c8918b0eaa4654a17814f06160a9c19a947f27aa1bc48cf8f610cda037c20a81f502760372429c4eb061e0ce474481f90fd61fb48db89f328fe252a3f8ce1300391fbe2e991788ea30cec721471398f61c4c5c442199ace025c10c4713a88248a234ec75521f91a566bc8b248b47472487e40ed999a474c6f58c5a812b02545e4809501da29d42938cc6879b0c340b7826b1a5e2502076c09517920f3404a85a30d2a3334280871116b2369c53a80ed0bda332a2d1c0950b462f222e1cb8d1af2261a2d1c6950b460c241e68095199a14043888b591b4e29d4842935701d9168e1e680950e26168c5e58b1709d61c5c4368dd3145a261c5e3849710b655643f68ba10eaa48f46bc8b8c8b470f3404a87130b863334280871116b218946d387510d3a03b607684030cce168c65347518a6217b42f28b648e2702545e48695079a0254389875114f2285c280871116b2369c2f888788ea31a541e68095210a33343b0850102de1c445ac8da7232a168c33385c70be228044b747138e26320c076471394f21a7672b8a168d2b02542e146518c3e100c6c845c3a6c629d204ac3ff012914963888dea87ef13ac28442d7892e2db2125caa10fd22892111c497179d02561e6816f0446025412582d685d31fac8e883f685af2a5c54e894b0b9e13ac69342cf9ef6252a145cb1104fa36dc54b4289972a35e44c6422381da13bc28587eb23220254111828b091213bc28587eb2646140481d86bd0c1a47448c8815107760fc41b7847d0906104408c879705aa05a2111c0ed09de142c3f691950fd6464404a824b079a088c0b782698b8613bc91482891ef62602111c3cd04960254076822309de142c3f6919502de0f3490482288447140c38d8beb02de48f41114095879a02541348a36812b0f3404a8269059e3b0ca5e8a9f0a022d641ac8da6859f0b5c1e6426981da13bc28587eb232209a45f587111bd60a2a134c0ed09de142c3f5919104d20a2e277922484d3242c3f5423b89362f12111c4ef0a161fb48ca82cf0476088c4c8423b9ef6228c4bf4095812a163c04a923b01db0cc4292409584d20f34076824b047619440b78a3705160c342e1809525ce4d2a145c2e9051628da174c16f131e395c0db428b85160ba2328c3cd01da0b5e125871305ae194418692e7153d19562f88df28ca31c4c16b850d0fda465454f816f1cae127e58887e9144108ee28687ed04d20f34125923d02de08ec6f5850d0fd6462c3898f87153d09a607683cd0e2249ac13483cd01da092c3288a37079a05bc1e6824b01da09a416b86510caa0c3428687ed0eaa1c4424f46558e224912328c7110e260ba438985c302de025628687eb2322) (q (ReplayFast.packedGroup 6 0x498c6bc8a670f8e2932483cc93115b0cdc38b8dbc800302540008759931e277c060894a800302540008a8d0eb2047608e8a9e8eb308dc356cab50fd646448c58d1324c6296a11bcc69151233ac9149191022d000604a8001046e0ba62ee8ab50fda1d546b382e929aa208c5c345dd915a33aa000c095000208de11b89e3132603044a7423792960cd475689de800302545468001046e2a7a13dc8e50fd908de04a8a8d000204765f58ced01830cc475640018002030455a8a8881831fb43aa8d79005b2a744188a4c8003177419a8ead0d9e053c5ea8c93123633ac26f8117061621143b087ed069e1bc49f993d502d6142461789110ade185c08d811d018208dc09f813b0eb21d743c98e69107e09ec000917b005a1cba2eec3351d5a142c3f684df8eaa24444188cea891f187c51b42a78f36123c9a241638cd61774a9c40ed83fe0b7426f8163048e033434040dd8c1e3b4204fcdeb10e21c8a04ac6ad01ba34e435682a701ba02540768b99199a027c1628c1c81db2e848be80dd01da140c3918deb199a241c04a4ba181ba02544388ccd17331ab406e809514ea0b141f98c1c920f13b4285887f14e91ab607680dd1909157627783271bf614242ae933c854f4d34076c16f01da0a9c8be40ed8d5a037453a80dd054e0254277850b0fd61fb48c89229232a1d5466380ed17320a942b98b628d5b0a9c06e8a751a82331a153c16f054d0f3619a934f28c90a9e06e82a7012a037c66642a78d5a0f3404a80dd054e0ce453a8c5b120e55646dc9230920f272c5cc8c1d18b60c0c9f746ad8d5a48f41e680dd17551ab638b83cd012a03745e282a7867229d45e38ba1173209e45b18ccb0612241c4e58c5b21fa0a9c08f883325262804a9b86ad0d4e152c2e5881e978f272ca2e8cca978b1c5c5d5830d04d6272c66584b314e92eae53a8b9917431d4c3d9d19123161eca5cac9411af2290a1e6c0dd012a037c1e68ccd1b822e525ccc9cb1af2307234ac69512dd2e56276850b0fd646445cc84ed0a161fb48ca87eb2316464419c8ba10d9e114414f8b9514ea054419a947f16aa4fcc37881f50c3618541f68791199619bc18486dd0f26175c0c087e0974313b419c81f90a161faca3f8a74879b05bc06e809501be3334276850b0fd646441e68b9994ea48a462d43cd89da1c5c28587ed0eaa1fac5cc87ed0fd6517c1e68a769733272c6bc945f14852e563f5945f142d08662e9825b04312e3e2e98c9c8a7f13ac475853f13e110462088796924f06640f945e59b4617941e145bb8b761812315c07d01b10b46306903a84330bec8d582d10431027e272831f02a60d0428086d30d7a40ec966862b03fe249c9bf8129013e49925b2ca1f0bb62a624bfc897048e080411586bf0c5d218e15a82b10232356c6f24627867a49820d0c62726d904260fc886281bb037408481a125f904267ee80dd0fee1cec08487ed232a3e040d08b65012a2a7405a8a212a9e0ca448f8a9f0d7a3a0245ac33d02a60c6c0fc80af2072237c68491be821303743f6919503422d9404a88b5152e042448f492186522a7a45ac8b5144224763f48a9c916b0c6c05791b30b8e525c54e40dd81ba068453345e584020912084c31f09ca0cf40a9826b25ba042474688e9083a1adc517410984d60cf435f82b08207042408185d98196033400e41a189de3a242ec8b650bca13bc3f59191245231d43fb873b01ba22d49068b3f0fda465427787eb232248a463a8f81012a140c18d81f9015e218c8d98c7909ca34c40d092bb12392426066824691ff091c06580cd1ca922d606e85e50e5b13bc3f591912452313a2f2c97f012a2d9427785e5064e1fac8c8816b017e382c8bf8119067a17640a980dd0a061cb418f88ff04d64b7445a92ff0e4123fe04a85d90fd617942778327232205ac05f8e0b0fee1cec1628b2f2a9e30ea46dd257112d1cb627783270fd646440b580bf1c161fb48ca85030e4637aca2f8b988bcb2d942f280dd0bb21cb205ac0b511b51cb6277872d1d1122d627293e50cfe201a396c0950fda22d446d872d0f6a326c5a685d32779236e18f86d1067a054c05791a31212366a45ac0950fd6517c18f84e50da20cf40a98417194640ec572862b1b460f0c0458de505ed02d619e815303f2382c45a80b50196033447f4895863607e405791b3207218042dc94828bcb176406e85030e4637ac4bf87eb1946025476084ef0e5a350464e88eb169517665b280dd012a140c2f288db0bb218a444a45d9971e13bc4908e8909de1fac3f69191245231ec8c884ef2452462c22893f30de213bc2ec492189de3a2419e831f09ca0c9c27781530fd64644a2f917f02d6046405f892104d64b7412382b90c4e1adc4748e8c91b71794277809511b63a24314832709de1fac8c8937b02d5236e2f284ef012a2e5446d8e890fd646449148c7a91b702545b285e509de3a245ca84ef08a21fac3f69191231648a49f986f1174217661ff88db0bb22cfa5d0c7eb232213bc91487ed232a38a42e3949718f12e5619384ef172a3a243f587ed232246540b580bf1c162e6667f87e917112e56277945f114d17962778b6501ba02545ca85011ffa346443887090d661ae44bf87eb0fda46448ca922924d217947144b9581ba328c04a84ef01ba25fc3f591912452517c6274b8f815e3dba5c6d1912316) (ReplayFast.packedGroup 6 0x1e743d091950f722d845ba87e919d6240c08588a283470054135850307e2068c5ea8b7502823a043519513252621148ca87e915164ce448141a3862e054c19491070c1a068c36887e517a9068e5b087ed232a35243518e8103462c621f8d27b16e900563b4801517aa277c0a38e8123021a8c7ce40159a922d8435187ed0eaa3a0400a400590f200041948095000a10e446b84910d5a35245b091070d5e1fac8c583f10b9231d416492e5062a02bc51489fd032647ba2e4c5f51c52123a1f8c8d7092235243578b610fda1d543f5918b0d5a0fc41648ba903f21f1c4fe82fd1556057a1f8c4911a921abc5b087ed07e21fac8c5834325ca17521f8d27313660fc462f4439800a1b4443c8001012a172424886ad16c21fac8c584390d4a054c8d18a9725ca28da352c5c909222d843f687eb23160d0c35292e509221b4428187210fce129475391a3131e0fc45e746a589222d843f683430bab140c39089eb0fce0fc466c443989220ca488386ad0da210e40a991a3091d10e62fa927309222d843f68d490d4610e4164896307e22bba2e4c5c90d4a175413586d1062a511c5ea45d584d613b416485d510921ee469d890515ea1a4c6ba46a586522d8488387eb0c1a462c2ea948317a917569728ce48b930d0c28192730bea240c6a486a312b610e41648af6887f1b4401b443983263ecc4448aa9015648bc9bf400590f2000404a8005087213b421f84910d5a352435785c914b910fe21f80af1bce13b42e48c6b29f2556454545c985fe55f4944443f89da0b04459443990f2000400280950b9212443568439015e10fc54e44398baa12445b087ed232a1d5419491070c1a1ab413583150d4a0b2421c819329060a4c9b589908d4b12445b087eb23164b9467d45d589222d843f6919509da0bfcabe84c921020b242e3867d2a4a20444b045c989da17240578de70baa0bfcabe8905087d17562f08ce6887f2d843f691951a921a8c21f45c989da0b2444187ed16c234ec9a8400590f2000404a80050b9212446a486af0d5a17545b087ed232a0b2463c80af210219f484c89fc8bab0b242488b610fda35243578c79232a0bfc84086dd0cfa171c408952512ad1726002849116c21fb48ca8d490d561a9435186ad0b9202bc54e843f862a0bfc36e85c7087d17261358b610fee1cec3f687550c761da4164889b232a0c5410382ff2616420436e88e504be19f42e485d50f1235d442787fa91370c544f88b0b05fa46040af819301de023c91b400591ae1da427682c91136220c002489b916a2f52441d1950eaa09ac18a888303260a54149867d01de42048c089e091070c5457c88e512b921e60008095058a2384436c6ad149920de64d8c0928f63282336c6a31d0114161e48ed687e31f342488413106d005658c8d671311000600a800106a305bc65142d394c64a74624400186a2000404a84ed07e2102c33684910a0a1fac3f6918b23a20b4a40dc07103d119b66a08a6287e329943568c9086a305bc00a41a38fd22f5a08ecba3245228c200ac00107e2328c04a89f3151a0d4424885090fda1d5400a811d034615cc43c935883471fb43aa8d790cda294200aca8d06a2124428487ed0eaa35e46b39195034608b44418f7b120e0c4c00a886d26b23ab416592c5233e22e45b84015892214243f591911c16206c00a4883987e15cc5c241a3951a0d4424885090fda1d54441840b11362c7c06081a291372a341a884910a121fb48ca88831ef61d546bc8d67061e226c51d8b9b120e3ab416592c5233e2f4445cc0ef11471a4c9e7489b81822a7a441ca9b01822f9a1a8ca8d19d2278c69d83510fda2ddc3aa8d79186215cc08e43f180020254281817707e213b424885090fda1fac8e8918b0d5a2a5c20582d287e313b41f889dd128a102c69d92c70fd626248c8922928be26ba1f8c4ed07e222e49a8840b1a764b1c1a887eb23222f5454488f724522ce21f8c4ed07e2220c69d83510fda21fc50d87550ae6228a441c4ed150e21fc22cd3510a110fc627683f1081634ec96387eb0fda28c48c887552ace4f546bc888287e32a1c5e9935109da1424a76953b0fda046435187552602226a169c6cf0776183c37793b307e211641698790920f31145f68573171509f613e8db6822f22cc08f922912aa46442058ce7022e277245cca890a121fac8c583352ab251949f98c67135e02fc306840b258e0d445d191d9167122ce6358c6720ee26ba453cce713ba22345b948a5928a228e6bc8a469047344c52d45dd80e60362000c095000205bc64985dd19451f9631381ff048e03343f245dd8d5a299a125c7e916e908de3f68a79114500060008095046e26f44f98a8d0496277c24886ad0a1224dc3f691950fd217744a6424b867207e412587518d5a252a125c94528fe229a11bc0010a0605dc04a8a8d046e2ad424888a50bba1fb43aa8d67232a1d44125886d1716208c43c4751861e46dc3a88aa0914b2ad43f687551ace1fac8c586ad1a26229450988b304d60c3491e8d2f0e2e288a11bc09519da025411b85dd862622e211bc5dd151a08dc1878a8d1d121fac3f68ec1236e2a72475c9b511d625aa3e3c6ad1a2624f2356c3351d59000604a8759012a00043e38a8d023a1ab42818c691512324c91495590ec2240c3aa8db912211f1e08e8907156a1fac3f691910eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb63a9802d0ead06de15e8c48823b048c0908a52816b0c4c47684b504f900b63e7814f247d000611b811d005a000404a80b509d2124428487eb0fda1fdc8c887b50e76549c0db831f09ca054c3698a2107fe49ec1608a3714b609f454b85d304b62c1c48f90f1011e189c135860d1b3607fc9b88de2836f0254000802d046e047405a84e9092214243f591912a4e0b245048439123d02d605a81b684fb12e4384872b0bda472a0dbcb7515120bec1ff92212976093c12d80bf17aa3a8467240b589d63a243f5919115122c9c46680b518d104760168095023a06dc27484910a121fac3f69191232a549c48e41b789d606dc675411d823a00b404a90e116ea13a428487eb2322549c510411d84fa00b424884e90a121fac8c89527023a2a7213ec237005a025416482c515ee10e461742698c4a04aa11bc02d06864d3208ec4e9092214243f591912a4e0b2441341178f463782016c11d04d200b45338095295613a428487eb2322372c627402d812a045c08e802d046e09a4a558a6704fa054475682d509d20eec7d78413191509f6135933884d3025408e8c92846f04749a6402d823a045c016934d012a000411b849109d214243f691950f6a09a43038289142a09f41658eac8513140c39184910fd232742e98d8722d2023c6f384a484fb2d3cabe8b4a84d313a424885090fd646441ff86a1018236045d780bf1d4108de5318b47192a13bc0dbc7e9107a1ee4744411d8002045c016811d036e08da125c30d1f6204ba11bc16f046e124427485090fda4654134824b10a61c4a134c26907fe14fa134cead059613a45c0957d170d08de56e8000823b045c0168001023a06de3868ec8823b02540b784eb1d121fb43aa919516ea359c3f489e0822f000408b816f023a06dc53387251a6213a424885090fd646446c080bf0682139418f8247109a218a0dbc1b7023a045c0b784e9092214243f69195106d06de08e811702de00040db8709063e13948e585ed09721c943958d30836f0474016811702de000424884e907fe1a8428487eb2322360405f8ea10e49047608b816f012a324a08bc50302ee00b40008e67012a000408e811704fa3ab4165849109d208dc17489eb2afa27c208bc1170e1a06da114c8c9133a03ec4e841b7822e0c4c2758fb10511045e11488a709de34ec3f68755232a045c7bd88f2823b047473381b6849724dc3f4894c846f142411b87ed232a0ffc24f955911d506de27484910a121fb48ca87eb232206dc31483ff093e4dec6c041b789d2124428487ed232a0ffc24f80c1036e263a08ece6709d63a243f68755232a092c08bca2d13c100b6016811d022e0b3c04a80af1bce52cc000828b04d213a4284872d14cd0a2e22c828b09be556453342cf805a047408b934c84d30b4c2058c90822f05bc2b980011cce045c24884e90a121fb48ca85d504d21fac8c890cd059e4c9a2eac5d50001045e00080950baa399c08b8a888bab0c54973411d805a047469844df973a0304529445987fe0b4a08ec02d023a05bc22c80011cce000414584e9092214243f687550fd6464413e8ead2ab2360416580bf217e023c0af8c752afa26d222cc001012a0a2c275816f05130a243f587ed23221d54448922911490a2e3148d96823b05bc01680011cce0254000811d1cae09a413ec49109d214243f691950eaa17d4205827d162109a624884e90a121fb48ca87eb23220304134411d82de04747ee42899a76116208ec4eb023908a65438945148e1ce4114411789de045a114c27d151504763f587ed23221d5408e9085114900b600086d30a0608a401685732346054c0bb402d8452025401684df0baa13a424885090fda1f340a9826b062a000419f80af1bce0a2c1448d9b01de504433e88f90edd0a260578de70516124414486a5082613a404a8503094a1c8c75287588d4b1a940004759877630f2352c33f062a09ac0a98e99015e19546b591fe8bab2ecc0578de714c652cc35544df805a4d32145ca6101822ec2144cbbb018229a2016c16f04520a2400080951cce2b741458759092213a428487ed04f200b2145c49109d214243f68ead01820b2c14589912afa2632145c31511ca2fa2144c00102de399c7ee80950fda137c4ef422984520a2445a80b511290a26114809505121a9424884e90a121fb43aa87eb2322382c05f8d8125e10a2611480950baa0004733849109d214243f691950fd646440fc830f25ce0cfc1448d81017e090a144c3ff051508a604a822902de1c9414446b18182299a144c16f0d6108a63b4822909d2124428487ed0eaa26f46bc8c08845313a424885090fda46543aa8001012a399c3c4830f09224b9c11480c10516102c52542298512102c11447899af21d623b4c0950ba91c9653380c117711ac65d98a6309de1ac474446ab818e52d2352c9bb180652ac1ff92128beb25246bc8a4a8bab3f743f687551222277a17cc1ff0c4d001617d82f9166500060028001012a33b427484910a121fac8c89527153d1726135819305264ccc6ba4439815e064c8d493d703f6378c03893d0802b3a0458e4005800200542488d490d5e1ab452d8879000200542488b610fee1cec6a486a30d5a001493d8e81146d001600280150d5a28821f8c2eb05ba0a5a0d1c7250fb900560028001012a235c43c8001012a005418b85030346) (ReplayFast.packedGroup 6 0xcdc37285c30d221b7c38b88830da2279c302819f27421c0457f8bdd04aa33ba380c33719de33dc66b881501f2338c6cc819724b1181619b8133044a181406b875321123b1c58146e5863a1a4c3bf93c08c0b04cc112808f01ae519c8448aea8b8709ac6c2941d245e357a1e3c26b078e4ebc2e18d7487430e840bb44e5897a13143728e7487430c440998439206d0c4661a8605026651d418883a1067233dc8f68a90862321340999475063a0cdc188871706950c4638184e5172630cc61c8a4925aa0c42272d47502de1c0c3808d790ea6462c2728a8f14662a5496a93b289cb51d40b787030e021cc438184e48e6335e43a9918b27e61da43e447098012043a381ce6728e91c064e389e5131621844a3468f9cc2240a32fc07d03e113965f08cf310c23312188c73118310b4e84282571c8104ce5bd82d306225524099431196f620f416981331b721c5c91e816f09ca2a441888c6e89cb20f416984e5051633da272c83d02660b4c38b816f247a36e454889e710d24b7c3814133993204cc9d443118622279a099c83d0266197c54883f317b9111e27283190b3e07ac0f88263088d04ce32f82d3107a04cca5387948cbf0b4c41e813319ed12e62f98709097224bc0c182d90c4a1c042be865e89bb137437186630d1e1a246844889819650a2427ce13015120f6444883d109e2caa188c31110d121e696f93d4907b21e4169883d2a92222462c8a5706261c5c44589b11ace1d4ca249191210a2e92445c16f107b22245f98889058a20f2444c2d3115a51d2167c3352322462c5aa93d5017e04641238fed059d204e054881285a70b4c677488384d654042d6857d1bc121de20b8ae48ed3183c3098be085a72dec54882d30ed2524c43b8c6f235e1d9c42493b290f30af461a487785a633da3e3d23d04d60c4c34993c11b0a507444580e126e21f1c1234815a4c6463440a4869a1fa359c65c476985a61da49fe8cf690c7048476842d39cce0b4c9d4485380260024a7847d589c23a0432987d52a29213e15e8b3a909b30d4302c2bd18dd0b4e1698605193120f615e8c4a8c0b1814677483786c23852413c201238120862498cae8c0b181475947698ed22a42260c31909811f5618c83410d221f5240accf723ca2f72409c3df06c20efc00e47f58fea179c2fc8ea915761a2c43947f589c254546e78f070d2218b46d547d58faa47fa3f4c16923221e6caa747e5864e1e7a3eac4e1109a2b3c6b5479f8eaa1e74aa7470398de372c67146538bce17e46b5460596f6181432994a72a9e1e6c8c882fb0e0613e491492d718e51c0ea53954f0f36464427c81690232228438182c51a220bec96b8c388e070bec96b8be08c0b3924548831f0c0a36bc38187690faa09ac3cf47d5a07637ac19f93e88f3f40ec13982711b4236b48fe476991422f72302c60519811aa62fc8f068ca7475454a4605952239246778b7b06860f14329876909f21c8419382192a9e1e6c8c8816b0c0a1f544f44605817e0cf49f28d4b0ab21aa4302465399de0c9c3f28b7b207618342e9825b2a9e1e7c40a84010ca51f965bd8703864e553c3cd91911546338a372c84d0e050b3e19e88da80730c7c27293e700710a2e38488690dc904ce25c8709059e04cc35d828a8fbb1b7c98b47d5a72225d412d88128f932a3c9b18bda8f8f032c00e47a388024ef23c4c33f23fd1da64308bdc874307e41a0831d1c16034c06688012072237c6d08d9683030c9c1d0417f82fe06043c9475989e25012398c61107761004398474f86321fd2398c0c72545104627d81510d9e104469f472d89a6113a392c30b10411c4e95086628d5f507407246a5832646a484c874f27ad1a8619487530eaa1cc474546959ad6343a2fac68b11d1102e205837e8bdb533490786668bab2b846b343cf8ba6025c6b39153079d170e0fe888e8a7f35ac38341d3849e074a26fd2c1288912d604280d8893f0c742fd85530dd5116617e84fb0eb5102e2d883ff8b06091a1e3c19327a207ac06b857d045646a2174c009019d086e10d93d68537429c175829a855704641fe40b585563802000c095000202d465e849118b6556453a42cf8e1212e4403852d059d02d60008a750002025405a8cbd1d5a0c9c64240b582de02d2145c6b51ad623a493840b58516140c05a8177046e1c3491e40b5851608dc00080b513360b144dc82d386261c347d842cf8c4a355205ac001012a02d41698ab50fd61fb48c887551af20b3a169cc810aba29ba05ac28b046e0cfc3698001012a1c3418980b5197a2ad43f587ed23221d545ca8d791d5a03046c082cb0b8602fc9628c170faa1374262887727c21a243478e0b262619fc6fe40b5851608dc0008095016a29d465e8ab501821fb43aa85c285170a2c9a642cf97fe549c5ca428b812a000411b8cbd156a1fb48ca828b04d60b3c16989cd12820a94060896f0ae6261a169c26b061a2ad43f680011a5e332a167c30d156a1fb41678d2f1392250438894490182261a167ccc914ee1c44a2480c117950a2e04a8001046e32f455a87ed232a1d543f59191172a3ab40608d810596170c05f8dc505160b3c6bc815f183e023c15286dd1f6e1a52167c00113950a2e4e58d7918350a26248832f0d5e22a213ec4dd0d2650e211bc237000233343568a74846f02540008cbc805b00b4a3383c70f91)) (q (ReplayFast.packedGroup 6 0x163c2e388f283a713aca5e81d3060e493c2848e6f1505074e275894f080e35120aec2a5141502be00081d30caa02bc08082910e8e20840ae84ef119a46443f583530a16100c656415d99d64214566815d04a617dc0598fb315ed208619885031c2e240c51c47478a060c64497831110410a4664981d38e8e195405781010a06074c148871f1146241c281871f062e385c44d88b485230404057865505221d1a0aec97b09de1d848c88755232a1e6c3f5927b170e42044bc815d16d90a4614888b51c2e241e84291910f3649ec2ae8978916b22d429182d690434d8c145d08523221e6c93d8b8883a7140c14588210622074c45ac0c72831074e16b81d312451d1e32a81010e8e20f69b18ca28e8f1954057810105161d1c70b84db082e1aac24490850ec2328439289bc85230a449a64655815e040432a8a88903b0c644974655921e4d3418b8a67103a140c32a85f7271a0a4441e48a78c7215ec3334655a97a0c9451084eb153a0c2445a42918a021b4c18b8daf0162054c7d385f7271a234c32a8bf115760b941488eab1bee189438348a5864a21ae30f9106903b299c2f993c1051652f454f850306222d843fb873b0f7749ec5104785a10a1d843aa8ff30f091ee647289d48f43125c66d4783926e0a944a6451d8bfe557a11ec76523221e0c3cd823c892b42142039420815f0404057934c820f02cc7d940af892a147405781071d063392083c527192102be0578de7062e02546d787a11d0613bc18b9363210a46443f585091246041c94447a1815e379c3a3c3310e8d147624a851d0f42000419884ef1c2e52b47418b73049e487c17d8b748f432d1c4508c908a3b1e8427780951c2e42148c8879b0fd649ec28e47a18662025470b8747a96e28e228ec2d70a11125654484950a3a4c84533451d812a385ca5e8a670e8e47ec54e4495862e02546d780b1092a17fc7d98df0892b1254283c50704ae093c50f450794ca094450a44958f7652f4283851d092a1d1e3d087b907ed14762038a648a0f52f428687f70e76299c24ac325268a2882206c49508191306353881e84f70c5413d440d854a10349ca427b84f61422223d20d16390b562098121092e13bc0a884070a0e14743f587ed05aa46443e987910ada3602125d549000104060808b9682e7051c0a0955282c7172c0b141018202111c000816f2a9228dc4c7824b17d213bc5f587ff02e622945e74447820228dc5f1824b21b505ce27795590a122ea40b987ea84970004453800102de263c51b84ef061a140caac850904962ea43f6881d17d1098e003874684970c34270870d1b4a1f9c374824b094a41b4090811f1746194c98042238d7e3782080c001177204044888317016236bc2718e17044628dc2778be90a1250643f682c9017e465456080d9292e01c42e3931f1bc5040628184c117720c4448883190f0217cc27080b11b5e36541ef810104c60efc1de843f1e0e111c2ce90891581130600084c1177228dc43582c908722b02260c4c1120e385c48e49078a061c8c1118bb9146e241c5f18beb163a2fa412d8f68920f0c9c27785092ab23ab43fb873b120e37ac5ea44c18002130405d891d9772244651b886b8aba263a05dc0b30bfe3ecc05d44c18a06138443584c10bce0c6439086e7111e2084488891d146d247e12d928c923b13bc48e885b179d24763f587f72322462c39d917f2a4e22dc08c8907056a1a8c35f86f117b124465158bb71a822ef2435c86b121f385c9a6486b9222247448f8bcf064e13bc42d8ead0fee21ac39d890e90d71fac3fb91910e7622dc8bf8907023221aa48fc407146924762038bb69223088c28687eb0fee464439d8bb9146e0c9c8bf8119154622dc483886b121f2f4c9068b18920f2e9c9068b1291f3050c09e8ff6834b210c0d28f1691ef3c0409c8ef691e7101c309825121e122ae26d8755232a345c6b18f6111562802476ce6f10b523ae0cd94de91d3140c25594c32215170608b85c11ec915b61f5856c91b7101c64444cd899a381246bd0fd1715232624d94b711730d4c63e46338c66160c23e48b5849e487a459c2c1132922b624d850890430c6441048ab811e03bc33e85c711560f7a453c223114b0d4c91d48a3862a226e2fb94b9271a199c0fe857b0c71225641887ec91230d4ca6d488b8bde199a434c4eb0ffd21360fd9286907b07f441e86390af61c7c333483d8e3e52e2410c6930fce1e0439048159f6a542a3fdc5f723ad1f26a2888d28f631c44314896c8f2b1aec35a88c70e0505b6198816c8eff0f5c122461b8c2a186c3fd4769a5e614b48e14731847e421238bc32723f61e6c3ce919102d614a40b4451f8b8e3a1a026c0c3009a147a381d20106be1ec2380c05f23f20112372cf39299e0e447954605807e0da2174c00b05d110fe03c80730039067e8968fe507ce450a099c133033e10fc18e80b30bfe46cc8848bdd15224d8c67b45c38b86051c0a48ef48b87408c0a18f46887f04cc0cf80b30bfe51d47d99036878f208467143a181c2497a188c31109c20e8446981930bfe0c749c681fb016646cc3c387d9022a4e24067862a874321940bb4311817605da0cfc13306220e8421f83c7033e4e9a1e3c31d06960b941e391a8887f04cc0cf8311274e243c1e3c0d727a1067e1d08e6715220c44099831d087e05bc91e83c704d6) (q (ReplayFast.packedGroup 6 0x142419687ed136e1a745a147e389d614243f5918b153e1bbc54b432b80fa22548de91e30c5e0f5c1de83df0fc60d5c06980a303e601d41958e148fef140c255871b0d521c843fb826b02de0c341ab942b1abd1aa6296852f0d511fde28184ab104a492c1d787f6904b09e405285030e420c3419c871b09c254cc57785090fd61fb48c587cd130e262c17594390cfa0d5c4128432933b4a64a1582eb243a090a4cdcda1281126561a0826b16124b34740928503fe3a4ca5745078a061294283813d1e450576503815d13ed264642d841315d1262e8c8947f15a9261e5068b17140d23e6a5e8923092e3b4408f8c5e80eb01d447c81f080cb01c403249759aa2111414c4973a8a61fb24b6c38f2251259625b93be92c307c40f5807d2725249e03b892691f3091c121857b07ad23de47c88f692b7050c81045c183ce17024a8d5351ac62dba4a7c40b0ca500ce01993a2927b0804124492da0ba117488d491d860e467a488ce81234a091a487d2891935241e2d085a70255195632a8246914b368420c88a4920b47dc48286410c8a4572482d1650c96457a0ccc19928264f5a481c2eb04de24066d0824491871b4c368871a914b420ca918da0912b16840f84823aa02490a40ac96512c217344a847fb9aa2230a3fbcd5121111eee18694488d63258c35880f915dd1ac64b1919f060e2ac2348c3190f021a443458d09048d195612191bd2376160c1eb426783f20c5413346539fd244bc1f391488b83389c12140ad815a0a9601a80d8851307fc94340bb812a0d4c49140af9f2a3bf2052c0af017602940804253929a2a0487e8a22814b0304052420582de27c2052c001061a094c1449549054a09ac0528dbb04090296152826b00020a24aa48253061a11440528205956a2a74085c7ed1a5e252a052cadd04d60c340a98de7021638f40528fad01363d94102853525a63782152c45100020a24aa482530a062b740b78ab5153a1fac3f688ab2316208c4a7428984a6000428182a50512170421585c88b830a2415282530002114428185c10b931c6c91e45c18da24f0434985c70bce36146af927f002208140218f6485130a9452d8289153d0a9612985c1156a1fb400084510a060a946dd88ab12950a9655a87ed232a2a5c1528a208b83094c54e84e58e1a1f9a129c001061a094caa48ab50fda13942e0826b0b922a72272cadd04a713942488253152d17062e08a83051229522e0d5690fd6462c4118a9e89cb170427245c99a5e19522e0c16f14fe1dc44a544e58002172454e833b0da60c34270870d09ca4f842e08653249917262288503094a00040978a9d09221384884870d27c241b42e3812314b223cc50941d39bfe05da05dc0bb015e074c080427b862e36ba0e9c0c103a61ac4248800109d2172470b8ab50fda1fdc3aa91950e760b243dd85f70ff609ec8408f6712691fee5058815129917260e986b1092200042748ab50fda1fdc3aa87cd0e760b243dd87fb0b922a0413d89428b930c5496589350582172449e47fb8ff634cc50280ef28dd1eee3dd86b083a703040008319125e1ac424888a5153d02ee057810103a602ec3588901018212442748ab50fee1cec4818949112a2a62481c32504ae20a4703894c920337fc0608315156a1fb43fb87cd0e760b244808a7d140e0b042e48c7492030b2418a882905822a0450585c914b902ee0e9850302ee02ec00046ab94ca493c53541d38a0605dc057810103a602bc06081008a0f140ca5684a52095074e228850709d21aaca568a6703a62882355ce170001074e1928900815f074c08080af12062b7454689050d560002482c16f04962a2c4a280010ffe2412355c8d70d55241653d850311ae22ac92049038202074c54480010d56149c482849b06a632aa46bc5031122240a3dcc9dd114225ca319d36313dd07de67088d713e9074e08080af03a602540fb8add0c661ee435546338c661aaa0fbc1f7020110362779559081a1ffc5008b370ba23172206c9ad12d631d420689aa916b13bc28487ed0eaa55646308b4121fa26d20fbc1f7018e52d404a86330f730d4c9b18dee8c674d8c49141f7812a05bc0fb80b329e6031c45a8501012a0cc4186946509121ee420b84db125a18ca3dcc4ef066205ac3b094650a4e1ee245ac0950a020cc445a841709b624b43198489147118ce20b850106be2aec319940891cb101c4f648b5812a140456188b483ef02542808ac3066207dc20b84db11ca241c06384ef02d651943b084890e4a25e2483c8e5012a140456181f709b6105c063833109de05aca3287610912465439282a513d5239604a8501158623942938b8291cb02542808ac3114233ea0fbc331116a07dc16b8a3883ef031c18481f70d9a0cc42778151061a05aca3287610e6a22841328d2f13a922d619880c71147519491384070f41226e30f861315351e0e3c1894883a702bc0e9810090d30254410d4bd0b470d4c2c741d3812a074caa4816f15ba2a7c54e894b09da1ffc53f83530b1e123c6a641d3952e074c2d18655012a0c344108a9d06a6163c203850d0fda2394510482183a6195454e874790d229fa32ac16f1295168e0e98a970b9a2a72148c5cd2306168c54041d3952e074c04a84e11b4a0a442158407258e2892148d4bd04a7493c54f41d3812a13846d2816f152e02540e983532782) (ReplayFast.packedGroup 6 0x11c00e810d1bf904a62818279014a003c70b817700ca0ce438d8e810f8e4a12032c503001e385c0bb8279014a01940948890829b07fc06583bf0146023203ac0cd262101960078e1704f202942818177061a0ce40a6812f1ff6019403a815d033222920aec88912120d8400e4075801e0d7c281800f1c2e05dc13c80a5061a0ce40a6812f00ca13944528353095216cc03a89031c3901d613c80a51c2e19f403a951901aa091a03ac4eb102a14243f587ed232246540ae8f6115f2372c56940659ff6230c38d93c10d2601d42e3827d283a0a5c14a8043050e07fc00e80cd0caa01920a6c279014a140c0078e1702ee04a6186833902520d7c111869d29ba266a094c8c30e364f0434985c70bce010c03a827d283a0a5c17b810503fe0074066807128e501d69e085c700860bac98880cb019a20da007c00f00ea52b42818279014a04a43fa86bd1bc21c8a094d4bd04f202949fe892280eb003ca5e84ef05ae530ca568503118609e4052812900fa01d43fa8723061a05bc11181f10b4e480c196814d05d609bc6d0812b22ea4e0405f85c7114605ac1848e7e829b52b42808279014a0d04a5e8489029a066c359841d1a79066e2778955065a101c0b489d51cca1e8203ad4c300fa09e405294bd0a06230c390871b12460c3419c816f09c21aa403a834d0d464dec6be4129a98652b4244850323b6066c1a0850106aa490c094419b8e421c6c186833902de1aa44ce923902533c5c42180790351003e0078279014a0a241a0812904d61f54740928521064a5c9f593710b362652094c279014a0a241a0832b025206660cd81eb03d2154c06a85c08253003c13c80a50512140c097832b081a1c8c0b783f70fda1d5418683411186240c0cc80bf019a0354069880103e20bdc96e8603010e3ac490894af01de141c094946505960cb48cf89b282531d5409487dd0422094c50d89370ee228620ccc279014a0a241a0832b1206003c281812f081a1c8c0b783f70fda465418688c3048e090c37c862d1b420bc40ff819912c216ac315847f011e0e1c094943b052e19f42d688b52ab254dc4b545ad8eaa519c4a8447f8c56019400e842125b110361a083190e1a1aa40bb8153016e02c447f8da11bf207fc04392650c56102c032432b84f202941448503001e11fc391816f061a1294195852d0b5a035499d85552a320edc20645ad801e0a242818279014a11fc391830d02de0cac1a084a5048e090c37c82eb10464c741aa943b081a4bdca8c432b84f202941a08503094a240c70e867d297e16b41959519081a0edc704838728764d92195d3ad0ff60caa23fc8c309c21c3435481770162054c18c8341120650e417b868b03fe368448492648513140c390816f04f2029419c800f051211fc740928512224a5c91780d528fa361223fc26b061a357c94b942a85234a5c9b242898a061c6c3548279014a0a24148847f01aa01f4975824688ff0a2400786c50a061c6c390816f04f2029419c830d11860d349c981e8869b1aa42708075112a2b3c095888f04de28bc357829685230a24281871b0d52249c0f8807d06d50a26281872104f2029419c830d001e2a3425282890b664d24122824705d603541ab8d5126ca4edc0778aef13222bda144c00f0a061c840b78a8d094a1fec28487ed0eaa1ac2094d1950eaa1e0c6b18290801f140c4618279014a003c3fa8723061a0a2481d834d1bd2049c094846b0c4d0a2613c80a5001e140c3fa8723044619ec3f184ab051211f62aa85aa8513088c0b7830d0a021fd449381f101aa01c406b933105123b1400e841f08fa11fc7e594ae8fc719ec13c80a5001e0d0403e81f10b4e240c3f147dd8fba1ea4148ca990522288a3f1c67b04f2029428188c3001e1fd4391807d03e2169c111830d0a020d040a686b3083a1f8c1d2847c8fc719ec03e83af03e11f764a689370b9a25220a6c6971bfa39740a682948cf709e4052800f0a061fd4391816f0cf612ac2d987fb081b20543ee84ef0a121fb48ca840d116919ee1aa867a8fbb281c14889f68cf709e40528503001e1fd4391830d068205bc4ce82230a021a74a048da1083a120433d84aa8d3b0d0437b86b30efd19ee13c80a5061a0d044ce85012812368420e8ecd09010cae40a80ef1cd222d450542238c5a1ae4a04400f8a061c6c354872104f20294461832b001e19ec4bf822301aa16ac0f8400f84d61aa42708339061a19ec03a8223250a2224567800e8cf709ac35484e102de0ce418687dd28721a2c6f086bf1bfa055426783df24be4ca2235c0a9008d0cae19585030e361aa4390816f04f2029419c846b0cf61a74975824503320daa34ec5030e4205bc195846b0cf61c6c354892706d519ee13c80a50b661feca998aef0a121fac3f6918b0eaa261c5c6896721fa2aca235c5030e361aa4270872102de09e40528339061a230c235807d112a01d4567888f025621cc351937b0d3901d603e8895237a478c31783d7077a0f7c1ab80d3014601d42cd8e1488d70cac281871b0d521c840b78279014a0ce4186899d104a11ac241931b096b3544421446b86f216b43fd432b8a0612ac38d86a909c21c840b78279014a0ce418688c30fee01f444a832b159e3a34447812b0b8e09bc33d804308d619d435b86a3096a02fc34ec69d14fe35f4aac8c628d3b1f8c2778d7d28ca)))) (q (q (ReplayFast.packedGroup 6 0x6c4f9801b0ea109364c0896b049a255a2edc0012a92176a03ac01b00ea092c10240758c0601d41628ca080eb000405885f30ede366c33e844d00ea1852313c2c5191d18561628c8a8c07006c16289bc8bb70004281838702ed06be44d81af146904a60948c9c8b83136c0a691b70cf21c9420d940f23e909ee13d8c068b6f2ef42938c9e882b095c38b40c387da031406187970e5e116c33784148b5b17dc46984cd01664da22cdc4ef064e380c0b580bf03f2225c4594075891601d22b6c341120506960de81a48aa7136c4094507861a220a26fc2eb09bd139627c878c89c352b434744cd8f923542133c0ab04cd13060808b92814b09e405240a7814e2132259c6d10dc112ae683811285cb0b948a8447f9bea04c207fc30301fd06be44d8bac8317062c5048a37035e296a07fc0ff07d510362068f6d04223d8a206d0b715da44121f5c4ef12e614220d7c1af21190f8e2ed8b8e870f0c7c497434f92321b6a1a6cca5191e5164606432f8ea61d543d9951e865b2ef41438c7e86570ccc32842f9849e2b3216bc40318210afe4c9828713850a2624a8bb8850f0cc40638403244d09ee6a08c0c84db276c8ea897084a726849d989a683ef412487c845521d507d6831914708aa44920e9c03b1d61068e26784cc8337171c02183d8833313bc284887f05f613bc284928d197e096c63a41658c5232146e78eb10cc234642aa8d6b1576534a0b1c16507d6117a094cd411949043621a83d8821746449ea410582ae0be205dc44312e901d6ab484132685019636983411cda0c54059806529e621f2032c0b3029a099c03a801c801f140c13c80a5001e15cc0e9800f04f2029400080b329e60c540fc82210136189c05d8573020a157408594c300ca4aaa085c00f04f2029400080b329e60c540fc82210136189c2b980bb020a46a4aac82c915a10416a5b9559189d02ee0008279014a003c2b9831503f202cca7991a90442026c31382be801f003c0004065829a09ec0588de3019a1772007c0bb1c2e01940828491001e09e4052810b295a0b04901887107e6248a085c8691511019603288c9020b003c13c80a5020a0544277810b064e043436682ff0a125564a0c8ead267a1fb405f8119232a20bca4b9081023634447508c7a8237152c6a491070ade19ac2db87e0821b0414085800f04f20294aac8327267a0464a0c80bf1a221a4463c410b820a13bc0a88065001e09e4052810b0d9a556428487eb23221f4c08680bb1c2e328c62788711916324c0908d810ada1d62086c10509de042c28487ed232a1fac8c8955902a201941e2800f0c7609e405283350d5a441c45493d50d4615bc08c811b021a385c9b78b3511a2311c184953702c61322086c6a304f24dbc086410b80ca003c0858ca3103a3282085c1052ab2042a086d1950eaa2cd44d481291ac6082c500410b820a0194007833504f2029499e94651152046405f86a326de1a446284105801e09e4052810500ca299c05d827b01de385c53f84eb0582296c43889911511041654f806504f202945338d4905821a8c7408a5a817701949a640b78eaa13ac920406582de02dc007810b020a126c0328add0176037c135830d1a5e0d4c1a78dee817709ac18692ab0966248a032c1050936042c05b800f0176019406fc3531381019626d849b0922122446b841706a61c940328c548177125c24884ef02a21b3413c80a5255652b490194c31226037c196811f116e255405d88f92aa64a4c3b0856f01e21a9c8ca861507c628047b087910a961e3a082c10b09de02dc0078279014a0c3428487eb0fda4654086819904d62b7491e945f1a5e05344be95370cfa3614a0e8105003a4a049b8805b0cb63c5c0f889668333003c18692e704f2029419c80b702160664aac8c7a833313bc28487eb231646443f6955902a20cd4a3f93d527e61bc40fa811b136604a62b791951ec219ac8ca86cd061628047b0882f0f26152c2db81a2821b13bc28487ed0fd60c34086826b15ba517c69789f2821b13bcaac810d0ffe317a086d5591365042e41080b7001e09e4052830d021a09ac09488ef02161422094c279014a0534135830d09d614243f691951a5e24dca9b867d283a3624940410d801e0c3497380b7021a109413c84eb0a121fb48ca8a5b153e288443d894b065e54dc50091071152175c2e5856f098104363a3894a816f05bc007830d25ce02dc007954904f202940868199025209ac277830d0a121fac3f6945f0eaa27d45c5891d01de4f3c98e868d1a12357c1238119017e505a0ccc4ef0332216c66e41998fd61fb4a2f875503ed043605b800f2a920434aa4819902530d4c0944199aab231e2094c49b1969043655788b4816f003caa48a9c80cb1d8445b400f800209e4052800f0a06019470b87bb02ed01960078279014a05342818065021a05dc0a98317016e02c46d78de3019a09ac28185dd048e12aca61894f067a4b740a68deb1b1218bc35f82b8821b0cf472f406584f202940a6850300ca05dc18b8daf1bc602c413c80a5019a003c2ee88e9021a01c406c410da986140c25585b322c60afc0f0955915a1019613c80a506720c341a5800f801e385c28188c304f202940bb8065025209ac19c830d021a3a049428b0911d602d40aec0cd100104361358339061a05341368de10dee1ad435d93710152) (q (ReplayFast.packedGroup 6 0x35e45de875504961fb48c18be6849b038c00d810102de0b145de40e3a6c6038a11fc7eb1159038e05280010036038c11f82cb050d08fe165823e81c7000400d80e3049a0d4c15f424d814a000400d824d058a0a1e1a98287182909360b7800100360d4c19640e3814a038c00d823f107209344ed423f8662006c11f424d82de006c41c862681c74d8c07180a500360b54126828b188a0b2e5708d788517000400d85032a920c441a9828b0659093600d82cb000255242ae824c85ab006c2938cfc85973114670849701fd038e9b180e30513006c4f940e3a6c6038a134c0b10be60c7c6cd8781022a00fca1190310a66061476740e382de0294000801b01c609a414482b9058a311215cc0b10ca90a260588655194909a60b78331014a006c12682c5047f08fc614424d8662006c647823f892e28e2071c16f014a006c071801b0b6d038e1628e83187d0196125894c8037003c00d807501c608fc03282c1185e21c45fb4205aab22fba071c0650202293411f801b00ea0004032855d0582268c6178bf70162138c280903b1bd61af432c80c7050e0f7ca0c8c1106ae131c1df8489013f3624240401b801e006c0328c3a8037093400d806504d1006e102800100ca0934071823f0036140c14482b912760b2c8c18d5d0fda29142e082c1147a027c45742b98aba166a144ca4f0aba2692071c065049a081400080e304d30c4c620424d80ca30ec0328a4d040a0004076823f00ca2cbc17d825b080e4882071c3410da6138c07180c0847f006c0328c08840b01940528a4d040a029403281011d0630ea102c06500360294604416784ae2b32081ce230829038e1a084e310ca07e4081824281830c6c43281f90fae12aa04ad5690826122c2174065858a02540008065003626f46bc87550fda0fdca5b84b92306326a04ac2c500ca000404a831f1b5e0e1c13c801b14ce326c0608b4d007222845dc814d0d020b1c40d8ad681831f640004095858a019413c800109d60e1c00d94b71916299c64d80c1057a0a2416a87eb189e324c8c880951bd640ec08c8167017e37a444b40c190b6236c2864095863e36bc04a80e323f902561a086bd057101960328839012a0b14000801b0a06322c53380c11772027c62795590317126c45c40c1850e22e204ac065058a006c6498a67295604840609559282e2ee462780bf00ea382c64d85cd169901961628ca10037025400d800102de062c18780652212081461d8c41047e46dc4d1423f8fda460a102c18b0036000405981f9061e089c2e3816f012a08fc4f58205060a3ad436e4205803600040b7818b221208fc0598205069d08fe0c5801b000202cc0fc830f044e171c88483031af2221c11f42058676093431692b48317399c0c5820504d20c4e00785cd165d09a6007809518750816337818b800205bc04a820504d2101c0c5426982de025411f88e4840b00040b78095040a062c275850b1cd609a20c5c18b13d509a6a1f8978849b07e418791c529e640ba00dc095049a0c4c386801b020200040528ac30e7e1ba428085c704d2291c61688a1165109a624880c1149623cc508401b800209343868ac30a021cfc00d809502de180c126816f00021c3418986e90b8e1cfc00d849104d2125449c88f3126d12564c78491092909a60b7809513d5006e1268001003635e456187530a024644467424d814a093408080951876149c526424d849a05bc04a89eb131e149c4a5424d840a000404a824c831751640c584031ce509366bc87550fda03dca2c830523062a5c0c5849b07d50816102823f812a35e43aa87ed230633ea0c5ccd906a632c204ac16f001e092c38880951ffa062c03a8c2e83171c443148ffd000201d433185ef0bc61cac15e8c68812b025400080750e221a44617409580ea08fc5448711000209a46f58095099a062a11fc711000209a403a823f13be37ac04a84cd057a093211fc00100ea1c4411f8691a7e2369c2f785550ccd08fe675823f11991a3e46383de8c07180c4c4467b80b604b2272c3b909c902569f880951b4e16962d2888a8cf3368c268462581aa0ada301c7b91289176e15e8c5082c70c2c3668121029e104c07c92c52aa61d4c8c887d30eb2058c6c044e9879e28521a7c2bd13690b5e4f588a112f10b2e2038a4a84d30c3c05987f30695092659782d721fa0d4c61241658c4a1992076c0b30bfe0c748d9407589d200042488075001e180c2ed86790a121fb48ca8165016205bc1348a3f02423ab4060941706460b2c08080bf0db618a412480ed1a0509a6000816509c602c403a849109d219e428487ed232a1fac8c88603001e0b0417f95272102525c51e867d0b8e0cfc1a78eb107be29141af84c7077a1e546b082690e0d05960b28075092213a433c85090fda465422886030bb6003c0008503149a3ab406082cb02021b6c36e86290b8e198c38889971156340a33cc6030bb601d4337c00f1881180e03a800f188601d430146558be61dbc30ac44d1b35180e007886c82cb01d400789a30aba293203ac0010c0602c403a8305092213a428487ed232a1b742e387eb232218540b783c5058a299c06081651771180e30a8075060a1244274801b0a121fb48ca86dd0b8e180c38886630c52252c060898e8c2b18540b78655058a328a32ac61502de1ab4328c2c514cd161e6fa85868c2b) (ReplayFast.packedGroup 6 0x62c705865f238e3a8c0658d892349062e08d94830252062c2bd91c70b55062e0db81f082530cf408d94f303f2520c0948d0911be062c10e865703da06de06a8e0a8317382c065818a8333128c9cb418b823608940ca833d29e607e4a4181291a12237c1878b5d01be1ef41398c210c46382c6d1818b0cb6079ca4392811d2605dc81385130a1e19d20c5c11b044a065419e94f303f2520c0948d0911be0c3c5ae80df0f7a382c6d186670e3e1454288927d0bb104a62f8948e8237034c705410983f252348d941018016002413380ce81ff1af404f40fd8d723eaa07dc08d087d00b607c848d082613d40a8802c81e7154485540df8daa1b5c09540c3868208e205bce910b6502c616c9352809b01340b440a580024ecc54a409589e60ca4367814f054e46448c593d516aa1bc49f9845b07da1e5a03ac88d17822fa2032c32705fa0b4a01ccd8b1539006e0009442801f17442e78b44800b187c07d4001801e019400080a5016201d4002803900360c2c04a84ed01be0d4c0618a111482126c201850909921fb43aa80b71ac5030e03280a50002001404a84ed00361ffc18580b100ea053c01c832f233e03d407880c30fd6092428540df800a0254276801b0ffe00e461240b79a86392a00dc0650002029405880752a9200140a780390036293c6228b3109de0c1c476832f184e467c07a80f106a6030c11f8c12814b029401c8a4c814b00e461d8d41012b006c01c8c4280eb02cc75f4005800a268c01cc0650072000404a807506a602946bc87532322462c458858e814b000401c807506a6006c6f7407580ea025405284ed1af251641978a7e814b00e400d892280eb025403a8d79003633fc276832f1539025601c8001000a4aac24d80de80eb02c40009549007201d404a8d790ea61d543f680a500ca00045c685a2812b006c49184ed049652f203ac0b1000255240328005051227ac4a5860f1da2047c9fe89b2807301d42768039012a02dc08080f32ab200144d940f389de054418180ff07d6142407e80f301861faa080c0b702020c0c07b83ea8203001400d82bd136d02de03a84ed007202da061d18b23221b3c19a8b5527aa4fcc378817f0185030605991c4816f01d404a93fd00c902c6002934c812b00144a5407580ea02dc6bc4075803600144f940399cd61422002c01b046e003c04a80050072126c1a98c10807302540078a4d018201942768509171a1faa002c095001e2adc0c5816f012a003c01c80b1251e001403a80c106522d843f682c1232a04042649081118a046a080c18b001e025401c80c1058213b45278c2702122fe2060c00f012a062c032801b14a20c9ca0c933d289e0402002c00f012a00e4058818b00ca00141948d49220e1a8c30682c127fe2c845fa954d17f10016058818b012a003c00240b1801e00e400d82370162138c03280c102520cf42e38101031602540078b610fda4654a4b8a4f2ab22fe2080c18b001e006c4994039803608dc0588095001e0194281831f01da00e46cd819900ea17cc3c08101240e10345944199803608dc03280ed031602540078005036e062c17d832909da025400780650332487c12d8a4a836f006c11b806501da062c04a800f0bc22cb2002c01b14a230fc5998005123d062e0b78095001e006c11b818b036e05bc04a800f0036303427685090fd646448c5824d147d062e0b78095001e062c605801b181a08dc05880651802125c1028b23251e13242e38a3f079a161a102c16f1802125c00d823709c6030451f833d040906de24d835317f9062e007816f012a006c11b8a3f181a1ab4601810104f50426032887f10b50256162816f012a20e4084818b191504260db8095060a042436c84ed0a1213243f585c7231608ea126c8b100c908ee00d85030e3e1c4c53341b7812a0c140848839003608dc0328c9b191602c40c584c90b8e17445a68129863646ca04acca1012a006c11b82b902510256094823b0bb6006c11b800f063e1e0404a801b046e04040db423b821213b411d8c8d10b61fac032810909da0b3c53440958cfa0254645423b8252042403a801b046e0c7c00781011b5e47f46438a6304e208ea094c129001e34c2094c129003608dc2818721194202c430a8d4a8317006c0c582368253299c00d81290212006c2818721046e003c6a593e52062508c2fc812b04e6322c11dc065067a13b4486885a8213006c1a840c18212026c0604101857209a207dc60f176d038e8f38660812b03ec04a40a58036460c67e406581c628dc07180a500020404032823b06a60a1a11dc101049a08ec071894a850f0cac520423b814a038c526816f01c61942032c10109da038c052806504760a1c52287ff12750a1e41c8943049b2afc6bc423b86660a1c0b7883904990196080833301c60294000823b00ca0a1c2768d79058a1d4c3aa918b0fda4b9442d8a7d14c2552454040659276250c24b82c5249e24fc03289488477040419980e3014a08ec143ca45092e21aa11dc16f0002006c1268497058a08ec355826914d109361628a60847708ec1628a628477006c03a8491058a1aaa080c0e300362a7a071c4ef01c6040411d824b01c6263c071810102de0b145dc424b865e35e211dc0e30202000400d824b17da0c1441c8bd1049a264c07b83eb06a608ea125c0e30036040412689930aba))) (q (ReplayFast.packedGroup 6 0x171c5fb8e0b0172032c47895271499099e1e58b9683f31b4c133834103f239b42ec8242850f0d046d0877e84d30ffc998424d892e1ae435a86d51e59092e3d48cb4833b0674585403182ea00c20aec243104e091a05bc0df1bf902a615585d1047100c601880a902ba0b1c12440a9869e02a49fe81b6815302a419c94cb0f621aec05b8fb116121bdc06a824503e207a42ab83d6816f532c16e88970a4e235406a85a7016d07fe886863f221d069626b8132833b2bbc3428aca82bb057414540a9a7fe0cf4054834b05b60ac20aec2c7062102a6115815d069202a20aec33d276902a611581ff001a0a540548175026600c419e816f0456090c06a815d03e207a432d819d1d461c6a0aec29102ba3c5c32d81a709de422a0aec287051209a4446824c815307fc00680a9008e0cf446f82a503fe003414a8175026618340b7803101aa0ad408c8d4303d20a5c2a9811306ae0d8c2d78ea31a121a7c0d2824b04d2364c0ae42978cb249e214ac1750266183419e816f006207e42a091b320722a942e386591d4642ac05f831726b61424372820483ff07fc17582710bb2225a148c6590c0d07fe19e82b082bb0d447688302806337840ae8175026648f4135830d0ae60cf49428291052e1bdc0188c05260e4a5c14a871b0dee196c36081f10a6206a2018c6f7067a4a14099826b0d6e11ec239871b1a12196c38980d50062090c0ff8d888e270edc2b18fc4852f09ac0ae87130523160435f937124fd05761868573067a37840ae8581048e03542be829082bb0c341358de1052e19c498e82ef067a37f41eb815d04850a4613586bf250a07c4148471382ea04cc1359371061a1c5c3898de08e2f09ac9b8833d111249fc01f8d888e2709ac19e82ef1f5a0a5c98e94af28961a346fe470d82661252383c369007e465a37cc6f920ae04f479646f98282052477c431b81f20c6a14dc5f91e05088618a822505360882372c86f06051b860598702865f0cbc0b889bc8c232504a9389c488b325644a98459126914a630893f51da24d6c294884488b30b244b1845916191b76533883d17711b6e83a8f4d026e40b236bc2c919351b5635c838d1e851b0e7a083e71dcd1ae624b86b5072e0e2c79746b587360e644b646759ad60ac2337c2ff0cdd125e37294cf073a0e4c88e4491826608dc24884968cab19d466340058caa001464f46af8d5e1ace4ff8ab926c62b62357cac112c62c140328a088d5b1a7456b46ab888a0e8229fc33f0a7d1aa6229845520e51a9e94b929e85870b241618c4e833306648f5469d85920b0456846918abe3b52340c60f17d519d63078613179919be70c85748cbf4a4485693348cab00143098bbc8ca32b9c5048b0510c22b020b6c0c7265605b2316c2f10f7d18a69e483670ff238c2248c49110c2126a046c1fb014202341e08e2c8c4f0b1461d44978266125a311c4d71015187e11c8c9b0e3233ea30ac615057e095c25c461584a2096c11f4603a22e527c88845f1868602d223bc4770d8613422f1c1711309178609982d48bb74bb49ec45598ab20a52125c24b0512174c2e8824d1c620a1a2e6c52d26b917062e08ff502863bfa2e0c13d02723bca057c0af0292051c77445b7952e2a742e78a748b4725bc2e889cc89db245c50b85d114ed138e5b28a72887325dc3f789c8824704840918a5887d73a9c0a48d3685df0bbc04d8292862f04cc0b780c1046e0fac2e3857310de0d420bbc387018e116a0a9c17502a60af420a4153a5ce0c340ba8310816b138c276832f058a0c4421c82ab065e13b416283110b4605dc1978133092a054c18b834f0b6e02d417c823a816b09ac31492811d0221c405a824729de4c722dbc32f036e0fcc11d927b12161e6a2d1c239065e0b1418884e309da04cc24a84390556388c1a74439826612541358d75062a064c21c867d1f5a1d24139459b8b5207c22c7c1330e45161e2aa855b0ccd15762e787a8879b42a485886470c9e45b2199c23707d60ccc7bd83cc8aa34e4caaf416989f205a2299c3b32491149e19f89008a1b13d409088ba800300044e943c780020f1a099c0010265142e0008ed28a1300049bb417d800205f2281c001150913de0008e0c89df00045bc44ed80024ea2275c001254d138e0009036899b000496a44c98002227225cc001163512ae0008a32893700045ef4497800233c224ac00119e912460008cc289170004660440f8002103a22dc001174910be00089b0882b00046374407800231c2201c00118e50fde0008cd687db000467143eb8002251a1e6c00114e10e1e0008a5686a30004524434f80022a42199c001151d0cbe0008c98865b0004460432b80022caa18fc00118310c6e0008c22862700046154311800230d2182c001186d0c0e0008c3885f7000459d42d580022df2169c00114390b3e0008b5e857f00045a442b980022daa155c00116f50a2e0008ac885130004556428780022c0213dc001133d09ce00089e684d300044af424d80022b8a125c00115f909260008afe847f00045da423b80022f7211cc00119dd08de0008a92843b000454a4205800233e20dbc00119ed065e0008be0831700045bf4129800232ba08dc3bb0821042619a84fb09ee21143b086f102d21a8c15540cb832e176203dc18b0196065403d81e881970cf408d94830252042416d82b12502) (q (ReplayFast.packedGroup 6 0x277c4a589f3065f048406e402d8266021418e873f005a07f603b807d08c500b6099817102ea34b49cf80850e7e069428c84fd03fa12dc06a82c31c160cbc31a86510592322c6428c9306c6299c00291431d3e00b2197c45905920cba10fcc9727b2298a0fec13302ea1f9c2c641af858a1b720a2c47b02924682087d0870a7204ec0a28efa820306bc0908208815f005c00980ce810b0c7404285610aea157c22192b10856149c1b640858aa604cc0d2831d0da234b405780d9016602ac2158463020214440428ed5278210ec344844d0c5a511408781fd043e090c12382e72869087e553855302664e7c31a85c30c82189c00241fd82662a9c0d28d2d0aa64e7c0219435048e170c00286270c8e45040a39018821f241c0f840858aa602bc09981010a220364215831d015602cc2318359011e06946968171273e1b442e385e9010a010c268844b082e106c20c854102560df4087824c8203154c05780d908560c7409980ab0166118c0d291cb0dce1f9c2f4821f0d1204042c6410f954e15ec12385c3000a195410481af2a4e1d843aa87b52a160f4432393408203241c0f940af826606946968171273e0c740878101022610ac2c6859b093e17fc076892b0f0e0f7c98f8635008a07f4a118185015d127e0d2836d272e127c0f9442b834a0c7405984ca8203043c0d2831d020218a421584b306da4e5c26585fb044912ce09981a5020234b49cf831d0bfe1ba4076878701660f7c98f8df10c6a011426f8f97015f506c2e08aa70b8602bc32084dc885706940c98da9093e14741b6410f821e4f04349842b0bd204048d684b31aea36a413789068967043c9e085c7008604cc21586930fce14442598d83058512ce368843d08960224259410f8b1a0c7408780ab0b35043e06981a5021e17fc076892b263e02c41758045055e34c2087c133063a118c1ac810f0d12225447e410f863a04cc0d286eb0dce1444087844f232e106c2cc85a7895a02ba2cdc19523de0ba2087c5c7008604cc0b8803f0226043c21e8017096515d60d2831d0dce145c099456182660c742ff85170dd1154e0ba81328a7340547f8813f1ddd149e0058009279603621b1c3631925147e825905d0c8e41aa26fd4f3063a1b4436f82250162137c2b093730d1637da284caef04ba322a277ccd901f227aa26ec133273e13740908ce489bb04cc9cf8a96896f1b5c58244ad8272050409e8ef0892f30ec1628c9a88f73cdc0a08efa88c746b4348836888c3131c20f919b00390ffe5a68719170d0f5e02685748797156c92543b7876e17821b8c37101290ede450849a81c742cc0714363891a322a1a4c5ef118e037ca4a42f998da0be47af820f1ee90be6106821121410bde8da88c685b7105415e831085870b0c35642c786321c547c4406d80da0252126c3b7049902b60a680ad00390936126809485230f648d6424b80fa166a0d9c58706d5057e23184ad08c105661a3834905ed04a626d830b0eaa4654392815f1402131c28f41259b12506a026c3272a9a1e6c3ce919109f20c9c0268dd0820705bc05a4095812a32dc092810318f904960ba8128812b04944e0812902ea31f40ac8095196905661a1812902b22d6c29c8d9e82b329b40ac8ca7025206cc65888dd02e22f0c2ea89c0836704a41b18159079e329a0acc129049605d463e81590e1634b425387e70365056665a812902e2270404ac09502b229b204acb5b052232c404a888d194d0256094824b117a05d463e8095094d0a460948a6d05b60be20acc12902ea31f41488cb102b2092c04a8cad058e15446e585c720090a46094817511ba1c3c5e1829110621d84a5283d719590a4663e81b3858a30420accc7d064e329c4468b5b0db205642e7866f03660a4456f8257011e2f0c352807b2801092e094824b05f305d463e424b868604a404a8a6d04962d6c1e58cb705f232d438583d79bd6367a17cc3cb196e0c9c094954d1962237417c8bc2849732a409481710aa227042e385ff01f2092a081c3cb14d90256536812911f604944e08095196e0f5c3bc870f0e1613e46588cb502060b6c1628bc303f230421ebc1251382025465b8327025232b416082c515463154608919105920cfc3a78adf196a0a9c42c8b5a824b05c40944095812a32d4536812926c62f0c0768b5b23aa32c438a85f309b902565368129021232b4092936318aa2f0c04a948516b50f2e1a182c51b3e30441f993631785074e1b2836b03a6342a18dc4b72ac50006000831b04f50d8e0b889c0858f0b1c62a42db9c462d6a163ca6d00b20b1c16d8829241a0b142f18b5b02e200dc4cc42db8f364644a938171137d0b1e193954d058a0b1c3b0879d2a4e15d45ab8c0f10b22b6a163c2ff0eaa467c16480ef064e0b14aa68b5b10622b144498c10854b193c8b84297878616fc49e429586d255fc1b3426786b2099a148ccb51d722702145c34127c50a263fc855f030a11241de8368843b12ac7c3821c84cf1bdca6e8da081971c545b340b980c24a5201cc50b02ea02e428580390196099a05cc0b902ea142a05cc50b02e2268c08980b88197340c612850b25961d4c69880cb11ba517c62140cb8a16032c133c1711345032e6818c2504ce00e205ccc251a064b2c3ae883f0eaa1e743a9919101f2310461d82c910523dec3d287a9058206745cb8c1d165e) (ReplayFast.packedGroup 6 0x4d8c11d41658b3e0592249d22d09251c862c394e08e3f002490d44d79eaa45541c79138880711b438142bd86060af4201403d83d207c401e93fa888f135c38a851885af104c24687da82ff107c659404d8e1e01348c882d70f3620a4223404d9c460134116817e809b2c74026882885af1d848c8879b241a0b149528979165e09ac9f58d2e82ff0b04a938e23058a2cfc5978b750d7a0052026c1510d9a0bfc193879b02fe013416b47198e1e33fa38bcf2521f60e648814713856a1c462aa85b48127024c3888e7b073a346a388c399072e348a049c0931a3d0a6e14d84de8e130c2c6db883b0f6e173c3d146f5864e1fa234cc5550d311bae9be899282db047c0b646e982de09ca373c83504751b9624680f90826498c3b087cd0859138619a850c894b142c25284e082a7054c05a46338e1a1b6437284a5020602d456e850b09c3138431946e5816a14043888b590b0e369a23acd4729b2495222cc47508b11b8e26a931e8dc3354c0e592ce87b70f6c42746d58cc207f411c41d5804a075403746b596c61ad45c346bb8152125235cc23902660aac2e884948d6b173c5c0457785b25122154c57705511abe99a80c31c5d1ab6852851721391aa6531811f18910f0e302844b002314b41e1801107051a7e27c8a010ebe48a20bdd4fb2309024e73b839b1d29001e0bd821512f2024c0788006864b0c946ef8939111a283a345c68b1e891a4682b905d071e3bf2345c38f22551a2659787e716d91a065b18f81170d174e17e94e28b4710148ab86130d0114be8a0914b0722447a217c5370a5a19fc2174439868a1e743aa92cb16da553466e43c38a5e0d7c1e143e3887225e42e985a2801f32840078b4b0ba20f8c663438587464e2c14a83848d0b3dfc8ae83c9227d141679b85051e89120619484808ceb357c6f68de08cdf4d8c10240a5a316029222dd08508b5101e11b811f080d195639e86a48ca30af420346338c1600040899024854b193415242d985b24c32316d05308aa43da22bc449298d07d60fa892d08ae114c82a445d8c5a18cc22b845d1fa118ce3b98f988c5b3f547f384551f3d18ae2c3951a8beb17d43158fdb07163f4a315c39707223f3a2facfd91fa20e347f04135a32e04d439644ed8bea13b2310c6950c424c0a314c55f16e9189e3bc831b09fa0f64a664623805a3e8a2ffc5ff1e420e4c87545ff87160e6478f42838bd23c141418149212517ee91180948bd317a41d3908f02620f9c06a8fa48bd30a0c84985e9211e0e2c09845ef89fa47ca2f4c1310506424c1cb930f2129178618d8cb28507482c14183b11e0a04f40a190351ff2111408183a08507178414190951e0a0e6c09842a980320aa441545e185064254098838d211e00d402e92f48507178478282830a3a127431242838bc23c1496892a91ff2425c14c8283062117862f081308bcb13ac12445e18bc2423c1d7838e8bc700241b545e1a61e4a6c81a8f05026e4b447fc45d59e7a45341ca91208b872c3c57989670a1a2bea2e0c8310ec116be2c391ba8b3704bc94b927f1d75165675e82488b231284065430986160c244bc418b842e13240c5852905a515d6396858103090b5e16b898e8ac300d414a421389a6084a2afc47f081a0e2c17c4227862a089a2a9c5d91d6d0e2687790d3037e427a037c38900dd124e1c48590881f0e242ca43778712103a04ac38906ed01ae0358094880b101404a406980d202521ccc3990129118e2498094872b0e5404a4393872602521c8c39101290e3e1c78094871b0e3404a438b871602521bac37501290dce1b98094873b0e7404a439b873602521cbc397012910de23184368a8317f43704539867e19d20b6c4f902d903fe28080fe8a670c3414942f583ba0bd2079c65701e5149e0d288068813069474642c7858e04ca177c40902650b8617082ee8a3b155429944ed8c4604ca07ec50101f9138e3a7813289bf0694a8a44dd81121792265c70f266912ce1648ae6895f33946498b7523aa33b224fcb6919aa333c8ea8c868933176c6bc448189f605ca1fcc5550c09004e009870884a3094412d8bb287eb0fe425783f482230c2c366882d0f4902be17480af022111ee9568417218d11e624c8094885f472c74286e284f709ec1a781b709f61054433831084f710bc15e827a88eb1c9c22a845320a1118e354906708ba458222cd0470e4e115c87a443b89aa0f7a21bd0592252115c899442b89da138a1e6d0e50d6e19cca0d83bf1b1107fe016871c83fb0f3485881fd03fd0f464b28eb107be12041de90e8863b11d423c83d885673c8479286431e4d07f685886430c92444a0c1c57b09ae145c37a850f094616ac32b86e3030610dca1a41e380ee01c400e41af8bb2091a076c00d002601fa042d423070500b60168085063a0694099851725521b9a016c1fd010a00b43a68133273e34b407686350bfe557c06a80d702ea06bc159862b1f66079c04a8c3b120a0f340f190b0856710ac099402d83fa1e1c04285ff0abe035c058803512ca24ac099802d0a2203540ba82b305863ecc69842e5931a18cc4a442b385d63fbc15994a305c907f60998085063a07f40998d2d010a0354099817507a2021406a813302ea1b7470582c287a304cc0b8939f07a110ae0b8939f096e0cbc1e8c2c30592382c357432f9926299c1978ca286fb))))) (q (q (q (ReplayFast.packedGroup 6 0x211acd730001088e6968000843b465c000421b9a16000210bcd4f0001082e9cf8000840b49bc00041fb89fa00020ecc49d00010706251800083571284000419789a600020c3c715000105f6387800082ef13fc00041758e1600020b8c519000105be28a800082db144c00041598a2200020a7c4d5000104ce311867e822f1b3c27c814f27e61ecc42287530f22109c8cf411180024c0c2dc8694821b4de437f41038c060a947e6914e81eb143c00040f185160002068c0011b1205fa060c00109aa165c09585bf07b60f7a05bc71705660e6c1ce90f8816b016404640a98b0606aa053cf570c8e3d02052c175000102861a08698811b04349e440839a4a0002029c171000100ce90a81492af100c628b80008037000428b824c800302d40b78273006602d40298083003604cc0008351062e1ce41994001816a00cc0188053026600043288304800302d401980310002014c041945d057900ce0008053003608e401984ab032e1304081849904e500ce0198133046e0004337403380021334019805306a202d40b782730002006c11c8d79014a1d4a019c0b502de09cc00080530106081c00d8239006602d40b782cb04e500ce1968529060500060508053003608e4099810304e602d4018823b000212941a783310e1a00cc18994a50ec246547bd88ab091500ceaa883ec8003040c05080b5006208ec139800105960d3a000c103014202d401880010266014c11d8273060a0d4404688e3140100060298033003608e409981130c16142c000902b200e193c80e40a180a60b6a046c01b069e020c11c85c70b9e122c05980c106a6136ca79823b10ee184c20284e480a702d4029801b02661724029816f014e09ca029c08d0bca0284046833b006648f405b903b252e1b5413580a901060c5400d81330b8e061c021860100a6156205bc6f70f110286050808d8152023404183150066006c09981931b52035c0f190991f66426c7fd80d08153020c01980a9032607aa054c0b5010602cca79808d016e0c54019801b0266028402285e5247a09ac19b88c30e36056474c8117207602a40be83c70cea12a4894915f07de3f82054c083016600cc00d82390bba07f493f821a814f02dc04180a9106221143b0821d1c9a05da050cd5f0bc90236041831503f602848d4808d0066035478b8248811b020c00d8133014e023205bc0830ae602d2041c083016a00c40818273016e04cc24a834f0d3e105205bc01b0d71020e11d80f509ee09cc0788083026612541a780b701de03dc088831081eb05bc078c0830be2006c11c81331942185411f858f0ba2445c3b48682810712e426485f1057e0b4c09982d5003608e44309085018e184c16787610eca05bc3aa91950e6e09cc1848d791ac63d8468b92c5065619f407780f101ea0ae46c282fb06a610140b683f501060dd413141958c864462088c01b04720cc4088821704ca062429940b7803604cc24a86bb0f5100ce0198195006601f42aa801b0b5615ec1028555003600cc03e85ab0af614d438881d909520f1c10581c1016e14e2105c01b0472140c097851e840b006c099871b016a03542bb86e683b3006c7b894090b1d065600d81948383006c03e8712832b0ecc2d9418b856202de138867a806700cc05a40a9803608e40998237080e0814295849a806705bc019833906760cdc1a3870d0b2a07a40c480a927a209ea054c273003608e40c5823a806702dc0b7820b049200cc942811903d2006c0c9834f006209cc11c84f9015203bc0ca95530f520cc42e884b8832b006c11c8133076d061e2e385bd00864b32054c0b700663784099801b0aaa16d4135830d295e0d4c05b8033003605bc105824903d207040c98031031209cc0548490806702dc0b7820b049207a40e094cb0062006c019830f032a061c34d81d9207636242bd80a12325076609984a50476006c1a782390e02218430980c703b215ec2a0848a83b33e3c0a18ee4830f00cc187834b016e00c411d801b069e082c12481e90382532c2aa8239055e0ad474e8187260a375c430848a806702dc018820b049207a49fd82e900650706018801b047204cc38d834b247a0c3c1a7823b27f618d41748d34816f082c12481e9003604cc05b871b06960c3c18693fb007a4a6447b40b785b61c340b7820b049207a40c9818904e602a61868555003608e415580a9042e010c3d4823b01de03e42b681c103b202dc8b783f68417006c09981bd1d7a06dc1a3871b0aae490c98d850109d6006c28382b5252e518a0ecc0310b42088c2548503078e04bc83441c1803604cc2e688f5050d06de0e081b7050507060ef8234836f07040ec8f1082a743ac0e390ce80370c7c0a9801a82ef116c1c3401b836e0d3c18f870d0036040c13d401b816a1ba419a8151063e02d4386801b0556082c4228761116205da105c30b061a1b343aa91951ac62804105873504ca34ba0bbc76116aa46bc0bb401b863e1c3430b85f7016625947588fb3106221143b093f30de24f5430686a30036046422092fb090d187645386628c2f02d430b945d0e45185e245888d0555149630e8617103d0c7e39280b50a4a1c340b7827315ba00c411d86330e560d3c1988727154655443b0832b0eaa359c455831e8e571c9472b80b48e4f1cc418940ab805e02ac06c4725816a06dc1a780310e47) (ReplayFast.packedGroup 6 0x1640088555243611ec19c92eb25b20f54059823f05ce0bc440b83db048a2e4436e82c117522cfc42b8c7a80230164126809325b2004200fc0a501a6012404c8061008e00448f385b103f6016400f836123e6043c1e9808903fa19846c4890e803f01242d8829d0a5a007c1b582e901fa028406583508143012403091e7272607b404c801f014a11e48cc8509016d01a62be8184809309342aa801f009201a41b59297019d01a6069824d003e01240508069026a033c09793ff0e0104d60cb80d3049a007c02480a100d215f409a805f025e49fc0968701067a106c122844f0402061209ac01f019f05141c586f8819b03341cc8393224d033679a838b1e810286126855506d20fe4006929706ce0e641c58eed02763be2024c24d0aaa034c0fd8049032e08e416a84170afa017c06f804709a2022402280a1001a0d840dc84dc814307ec0cb841709a2022402f8d8905123a4c09a4049849a155400f80d3241e0dac0a782e9009225941ef8083057e0ef42be90e9253101260fd920f0436155419882130142120c23c811914fe0f1c06e8cde803f007c066800700923d22066c01f049a012406980691e5a3cdc1f28f4680d30fdc32d86571d62086a00fc061070201247918f3701323d1c323806101a63b5c034801f078a033418b8f4523ce033c10895051e8608b42ef880d04bd03360fd80d300923c8c79b80991e8e191c034801f00c2348468f83d9082e4e4c9e491e705d208b41fa401f9a42347c6638505003e0bea034c06101320124069801103f63c8c79b8f470c8e348468f91e70cc20f6420b8f15272608c41fa4049809201a403680cd073605e42d880d300c20264023801123ce1c5c8af8f7f21be3a5c130831d22b905e6066839b00da034c0248061013216c4087939323ce1c5c8af8f7f21be42d41068414821f217413140cd80da01a4069804900c2011c04c8e7921f23de48a190d704c245042ad80cd021e00fc302836b07a60af42d840cda28239e40698061008e16c417d831d003d01260e9838f21ae034c0e9838f019a1b2c098824d073a1554029835b228e012402f8179028640520bcc3a1047249fa024c691021e01249c4854f2289033612681d3071e43e4206839d01a63de402591eb029e435c213914107be05e413083bd019a4bbc8a1442783a60e3c9c991eb1cee39e41e982bd084e0f643a1841b06cd109e0ac914882f3435c8f5814f1ef243e48a083df062e09841de80cf228602840bc440d8392435a1cec1d3071e034c126839d028a050c8a49015000e00fc18b8e92873b19748a441d3849a446c0e9868b073a1974897439da236034c7b990ed049a01b41ce909d041a103220ac64724a110361fb912d0c8e4944868439da236074c3458e5b1cb247ac9c983d3057a1be40a1805f24fe40320e9c0d31ee643b488d824d0b8e19341e4821103a6331c0a78eb102e2434495988992259074e876911b0c9a171c0698f7300421554206865b03a6065c0b88eb123d60e7484e82e900da08b4142440da1da034c7b98211225a4acc8684407832e053c9ce434f8e220f1a154c66b0551093e4ef8c93069e2a2203ac24f179201d44c743ff881a0ffc203440d87fe45c2203d1770c8a445a1ffc3ff0c7a192c88c43ffa2e6190488843fd9aa608bc0e587770f1621421fbc57b08f90fd676b8f090a7a3d0a1f6cfbd17c50f1e8cc846304723392002c2c900090ede231906c84cb4a5c2d340c384ca030c996439d8b0e0da21c8c47d0af6091c13288350b462f8a1c3c06729020e6c36d437584760e02189ce250625007e1c38375003d0e1e0188e3b002100be18a802f00fe52a400e438599422d344de888d19090d4623c835086cf1664087418f80a6039200fce3b0035001e018805306ce09348f5921b07f20dd400f803b081a08945b1850500d201b41c28f79026240548a0818f000e1daa1c2c68b071e0f247b943678062035c1b38d4723d600d48d6840d044a2d8c342838d1ee60f24895436781ae00c47bc8d4706cd0dd632e813308f90d9e88d90f9227e47ac01a856b026246b4425852f23d2192c4028e1a86a3014c0528a7f1916275c66f848119b90d3e0be818719da1204675434788c606d41a342138cba16d2008c0110e3e479a008c34b073e016420b81fb032e024c268801106d2181400482128697483c1b283ab06ce14b404e824c868f118c1b8911a814305dc0504213832e084c049800b12610cee0a7815723610ce60fd847d0e22497219bc94b0f522a72199c2d51ea6098a198c1fb0cba08ec10d85ec865b46e49cc432ba18643ea18fc31f0656450c1c8912086570e5c1c6912c863f457c898838b22990006223800082ff05fc000404d809a000218dc71900010c5e371800086270e1400043118d5e0002187d1cd00010c369928000860b1ab400043038aea000217dc62700010b6e2b0800085ab559400042d38bc20002167c62100010b2e2c88000857f32cc00042138426000215ec5ef000104d609a8000857310ec000418383060002159c3ff00010aae3968000854b1a54000429589960002145c31b0001074e0e9800085070a5400040cb8196000213dc707000106660cc800084e7197c000410982120002061c0c30001099699a800084c70ff400042499c9e000211fc8bd000108ee3bc80008473148400042378e96)) (q (ReplayFast.packedGroup 6 0xae01884d6805300ec90d80bd29fd00860018f311e760e2c34580311ea9000e0498029013a021405690e3000607248864003a1c6000c0008c57252241bc01580190eea47a403f81fb08ca076409b92d9272640a47c190bb1aae00842a1852d03220e0c13c811480ff000462b906f00fe111409b9028815b02142bf954723ce4e1414e800929fe076411d8d01015a0e6409f905e815b3f8c8b283e92281024e014809d0006002e1cf81fb01260a0c0058009070607bc2968365089209ea04eceaf0aaa363a042c0291e9615542bf8085013a0da2042c14f0afe1554aa391e7053a07ec0048ee306d6076479d81711a02030a014c0ad000203340ec8855019a07649c98f0d0a9211c477f846f005611940fd84511a52162400192d91db200a478c81c300321dd48f4819104f20aa47a892c30109033679d85b11dc642b4061c3e91e9d02b6000839b00624552049c3c3242d01fe1c0837f0a5a178a036c05d006a0c4a003c3b1006a147492593c90a5a4cc401886670622001a035c147203d01a6061862e800f15542b1800701a6035c8dd807f00d20e3c1c68f4c80d30ffc09885d51e8201b403583951fb643ec034914a80ff0ffc0088f2b02621754875911f1f9e01b4035806984660a12008d13507363cd2003d1bb00021224003835f0aaa158c2a883ff003e004489c913521ee44ec1828f7703ae153200fc1311bea2e02008c38d07ca45ca003d1eb237614b423e83ff198e0894296847d00a627ac5c082f908fe025c1c68f848003004401a801f00924b2400091eb06960da471d819701ae157c11280070cce05c40bb85af07fe2e02003c0110002007c9648007003e00440008e3b23d64b2406b855f044a05e200ecca324c6299a009c21f19210006024800102b2007404984bf02ee004406b8eb10026007c96480d50bea08ac46a80ad0ca601fc03440ad8022007c96480cc803b00040bb801f015a4b4c2c0801c815b000400880d71d6200d49e484bf02ee024c06a801f0e524c1c98a801d08da1bf2049c01f002204bc00084bf02ee056406b8eb1002601c401a93c901aa029404980ad1ff634c2049c01f002200040ac80d52592024c066c4630ca5024e05280110092007c96480d50bea024c03fc0c71511004e00880352792014c052801f01da01fc35380cd0586004c15a40cd8022007c9648049006a0c7c33281af041204041db40138b72160418186391a22004a000c001003b004406a801f25920d1c1238011003e4b24024831f0bea0fa400e814b1461007606383e907de01a488d40018436004401a80d7029e033403f8b530002043c4b28317286a0074094813a82f3118c5ba413b809207aa094c01f210602949c98563016e1c7437d81291a6204d6138853882533fec8ff812e821f000400880cd16a600d403f805901ae03541e993c907b2106c0f189290aa649e4111863481c71aa46488a6301ba325a000c60d0436014c00f823f0002038c07ec9df1296218c4f940e38022035c32c823f0c1a007c96480fd01c6109416b93930aa218a2071c23f0022035c00f810f026a04ec094876101c62a7ca938cec81c7038c194935f151104ee18d93f3153904d6008801f25924e4c2a8855f16d9043e00880d5003e21144248755232a1d9c08781291ac628049c9855116da085415b410f86362a749318cea81fb029465180a51942183404c80e386163b449f981392ad5033610d8011014a01c402d80cd05860ad411f801f260a19dc940846c819b033410d40cfa5160cf40ae40cd803e420c008805b00e2029415a82c28143014c05280a1015310dc0fa864f08b1028648d8a8913be324c67583d715ed012600880491a8e0fdc0a786570cb605c406b8eb08093004406a801f075a0d1c00880a101aa091c052801f00923ef45ea404980a6091c03480491069028600880d50022007c1d683470022091c388801f075a02847de814b080a0f1a050c01f17a9024e5d182c1176501a62318bd4805f2f4c5d9825d1579007e00881fb003e351c28e9189082e2d4c02c82bd014211eca8b83bd00d1007e008803501260b6c06b802f27260dac9e481eb0a5a259494f801e805f07ec008809305b601640a79189082e2d4c26883d9077a00bc33080e30606020a017c011006a07ec8c4807f03d6105c04982db043601645a983d9016e0cec1af83331b1247840a784d1077a087433e80a5015200bc346828f0e3a04ac07e81a306461bec0fe8c9b019a2e7c8ce40cd97062a642918be48153004401a81fb231201fc0f5841701260b6c02c8b5307b202dc19d83331b12087433e80d701aa029402992832816020c05880a904d24d9c0fe82e5187603dc7348c9d057631da05bc02d2782350a049c1fb00a6004401a80610126462403f8059014247ac0f540a183f6462401a833b066636248ef4093802200d4029806106d60e84296801e80c3105c072401fa6620afa008c01f01b200ec029801106d653fc296824d070650ec03185a68023004400f80d9255e018412690ad081607f43308ce5003e118c1f640618022551c0308092813302945334093819a45247a4838f225d018600f8899048e007c44c80112a8e01847de834717a9018600f80d90076486c059954700a602942ff804908c62dd4128834e8093118c1274011803e036420392af007602940fd84170476) (q (ReplayFast.packedGroup 6 0x28da0b1c123153e0b141608a4d14b6216451082a723161bcc9ef866d091d05861648a0881d7029453380010592092c50440e3a9aa328c43c8a66814306f400281831e2d001600280a081773cfc79b84531e55001604d8001013600140e9824d0b3a15540f683d506ae0d4c0de80bb058e531c07180b31aa23c3a071c12b118e053c32d81590b8a06a440b94c502c2039205dc005037a51440db409b8176026a00dc0bb000a074c00d8010817702ec00281b68143029405040bb837a00ec1d79392815300c433140a1800a424405080a903a6077c0e6820c8143001405040a9800a074c05086d7015242441f286471e3d02a679381c71e3502860de8f17274a06da04dcf17000b02a400281bd034602940c2809b005f0b2436e4005837a026c05481a306a6014c0dd80a5000a097412c8255176200bc5158b1513061234278802d02c63282002c0d5037a02a40d180730392026c0e980bb0362014c0dd80a1032a07f40ac80eb0316001471a81f707b203a433d400583a606f404d80a90346035405080bb036206ec1a9805301d6062c0ca8159014a01cc0e4800503fa067c72390f307b2115421180e901c5062e1048fc921e60f9c87f40eb83a606f40d181fd07a606540ac80a500e607241aa83531ffe1b4c11183d908ae163421180e501d6535a050c1bd0152026c0e980bb036206ec0a782370c6a05c411186f70df602840c5812e837706f405284b6836306f405483b10347078c00040bb837a07ba054c1bd03de06f405d803b035602a205dc001014a074c0de8fff06aa035c06a8073096a07ec0a78171005a076c230853501062aec38e85810881026e0de809b0b5a35440f78842813706f40f780d50176026c12340e381c64134321904e81c7191c3279070817706f4000803b01534e4c421409b829a10fc1aa83b1006a074c6d080d1034602a40de814d087e0cf404d81d3006a0ec41aa8da101a207bc0d880d50c4a075c0df838907ce3efa054c1d3006a05341d88355087e06f46d080d1025e4a2c0d180a503de035405482c901c502a60fa80a9086e117405d81cb07ce4102068c41f01a2210404141a3829a10fc0d1812f067a039c10982b08137026ca288e6d1aa1068e06a83b103a6084c22c8355037a07bc11681c51aa202cc0ed85650656073c0d1809507ce1ebc3be81ba839f073c87741bb922a06ec7dc41cf839e43020e2c5e903623f1c1f38389038a4302109c3551b42053c2c0812b23c60ef49b0420da1820f94864411d823a1aa200ecc8b137a519c3a98c9323220072100c30912f632820f7c3b30a3a00ec00041ed829e04ac1de868e83d707ec9cc837b01be1fc20edc14f025617f4abb41d383a60e940e983a71e2d06a60958dd70351074e0de81db1baa074c78b41db83a6000401881da83c700ec25341d38afe4c3c0de800126ea155c0db405d80ba4af20e4c15508d506b606f835500b1069e66589cb1976333453a84e11979065688081952221068e02b8055207d0636316910a830714c49cd40f39f02272a024c665215a1c84008403d894e0002015c57b0056155406f80f50382196c0cb8d47243618ac21a8009008e19e406c402b8056196c02483b3006500ae01e865b032e05c427384c5098601242d4818500a600ac079860d023204bc6ac826b030603bca77930724fe0364a988315006e187474c8323014a014c0c686b30ca603f45048b0b09022c320c6c0a500a60b2453389bd2aa632820c1c0490766409a01ec0a5034500ae2bd81a5005a4cbc10b803d0cb603b48e582df0056060c0d1402b831a00b4997803d0cb615ec07682170056068e0d18048831b069401e865b012608ec90740b7964a331a01ec57b08fa00b49978217007a01f490284df0b1900f62bd847d007a06ac111802d265e4d240f480b7272d00f62bd802d265e069401e84df08120c6418786930b7e06340ac8db30c620a4a0c6c4df0d264e5a01ec57b08fa00b49978021039206342ab81a7035a00f413241c9805a4cbc2bd847d042e163403e81e880c3018404141c3926a282c501888d13ed06e6ab08025217103ee06b80d501f506be1ee81c1255d068e2d4858c830b092c0c2419d82fa05dc167860928d21b243638294830b05f42c3818483230f641b6418582fa05dc1678179814a0b0a09fc3a911022a2209dc19d090a3e4480e83e7202104de9528b4c82530b144d14123864e248208fc2fd05fe27c208ac22526d2518a087c6c50b021b0419e846c82031b142c086c10cee0aba076c4ed061d033620c8671055500662b4859324a60062061c41301f21ff4a3340bb8246319c08f8a86816b15ec97440ada4323cda04ec60f0c26264a049c1fb035605c2042c3d3299900460498011010a0e3c7a64093a29e449c1ca8f40810b0e34008403b807602940e08445088653a42c6403b81ea029404281c100b20d8421a80b525b200ec2c6408585da0b7c6e4858c8077111422180bb07e2089a015c4a70043008401d802b014a125c01880851e5219347a040858382014c0898031010a19344ad40858382014c089803102864022012c02518a61db40ea402b814a00aa01cc2c5007101fe01886668077070401d8053022500ee01880211eaa050c819402b806251dc2c6402180fa02942c64003807600841c783932282000c015403b8006008488f83990d16) (ReplayFast.packedGroup 6 0x1c02e401b800e03540a38fe8800f0ec4006801b00b6001c011401b801a016c06a80070036155403b85b50721016e02d801988e20062003c473000d01761d980008083051c810803da60e08ec9174035807a052401a403d849a15540008f49229244bc02583e522d601748b4803d008208140498033204e53bc329403da2163d240dc8000806b09342aa8f411e6a00d401e8f5500ba0f947ab403d800209342aa8f2900d23cd40368f1d1e6a3d042bc8057012a1eac01e87c11db60f241bb406d88a2409ca7786c280bb195c02e40699e8218ec053864d1eaa017602e81a5029e42aa02ec17102ee02d201ec0d701a61b0c79a40358282002a00fc01f006a002c01e8fd71fd23f042b58d6d0f5e1df43d3403d803e003401a803d031a193c1f386e121a900f600f82d3001a00d402983e721ee4354327822f0396354c3bb807d01ae1e2c3e0895d1eee097c04b8376806b060c00fc3a7001900661ba803c801b003401a800100ba006c034823b0756492c28e9393079606cc2a883c50a8614c408180d501ae06c400f838d003101a6006805d0036000403b80d500e21c441c8405d800242bc3a680078476001a00dc001255243dc89e801b226a151c011823b0756492c9c983cb078a14c4852807f01aa035c0d8820f1fae398c7bb402380e2000200dd0f71a8e14740f783c50476035486a81e701ae0adc7eb851b1eed00667c291711fd642f4040821506010036000800b001a1624008801900461624008801b094e4e4c228846f1eb60e0c0e88f1d25860aa47ac402380160e6c948915b004602448ac40238736006c9c9813103ba129c22882a921b9006e11d837e803300342c480110002002c29680191aae0e1a00cc589002216142c1853700b23d0469b8f571e3a3d6c32180231eb2151c00c801b23d60742011c52d0a6e110ca118697094e0d940d2830f07a611a2006c00d1e9a000496888f6801b04f4005d065001601740118d47001a00ca02ec00b001a0174034824c80bb41d400583a70329002e011800b20ea0e6c1c683971e02416c036906c8017008c6ed8ddd1a8e002c780838f20b5008e011805d0aaa026c82d838b071e41b478092d124964aa40f78ff70476411403b81e70e221c4c81e829920fe09fc214409b80ba008c037d1e72a8e002411d94fe80bb008c83a839b071a0e5c780905b20da4aa4857805d256e03b483e907f037a41ec2a3856f0cd6190c2c98665100a249430d8cfc804706240118f010e9a01a682d83e701aa3e82011c00d004641d4033824d00ce0652011c3a520b6003410d817707ca41ec05a8eb101a60f9c7d0400d801a0d541d183b1075e0d5c78080f520b641d40e08ddb1bba008c96c81911eba41e4442905280470ebc83a83a320b600341e2906507623c04025818f1fee008c0348421013601bc3a087c106ee193c8294069898e0ebc83a83a320b615ac00683c520ca0f9483d80f502da07040d58ddb27da108c29b853b0ce601a483e863b0a8e124c1bb400d87623c0407a816d0746416c1d7907520ca07040d58ddb1bba066481e83e707ca3e8483d8da309a206744b482f5001a0d7431d8649040e108c7159078831f41941d1905b075e41d40e0803f033a0f141d1905b075e41d42b590650382063c83c85450c920ddc3e1880903ca103a0c7c03f01ea376c6ee818f07b106760cc836d207a156c4b4864920f106560198f0120ca0e8c1cd40ed82ee42bc95b86fe81c7299c09080e2811b029401e808d0cca082c161858d04d6014c07683190b02214c2cd82b4831726f46278c8b14ce22fc650418983f606ac10d408d8b521674076858c80e30164253843503c603d4018801101aa00d40388b53052201fc046914f030744d41f38fea811b035c01880d5011a3f7c8808f7d07fa4372046c0d700620e347eb90f71eee0ff486a407fa2aa44e41c6917080ef000403b80a901ea02340c18d0d03120e3468d807f026106266868d2300fe3c2a0c1c0a900ee00f4000803b031207ca046c0a900ee00f4000803b01ea0e3c1ca8e7d1cf607cc03fc00123d60104046807e815300f4000803b0152065c07a84350aaa167c06f85c7008613440cd8077035e02f68d380d8815300f400080bd005602a205ec077000600f4000803b0aaa167c06f80f500a6060c05e80b306e200c417882df05ce0bb4052866301a61834121818b1b9223820c5c9bb03162d1a0c1c03d000200ec2cf805300ee000c22181bd01b21c0c0528031017e19a4331830d06e20dcc306817d04f24f440c18b748317298c3c28bb2830710946498a891236277c67584f91ba2387c16085d70b961d8446c881f0eaa3fcc865417d91c2324a03bc03d000200ec07a807700e210d4221844516a605f42aa859f1a8e079c06f8619014a0a64469829106e230bc0c581830c49062e1628b46830709fc14088cb1b1905f601e8001007601c45a9843500ee03d40be8059052105f603f800082cb00c4000404982c205f4075818503c605940bb834303060124332829526061c142aa86c71a620b8c0c58185007a0bbc0ce868d1ae901260c5817d030a195c024418b830a00f40be86630056199a0c1ca8902c205dc0be80eb030a078c2d282cf025e09cc1b8813f20b5058654f8a8909e603ac0b08163153a061c1058a21058a293416382ef01da29d425381a11782)))) (q (q (ReplayFast.packedGroup 6 0x8c1d980d9017e16a400d4023800206140528335064e328a00dc0eb02d61d8411a8053014a080400d89bd0eaa02949628c8a80371d843aa805305921ac200cc3af0205005e27a81210de9004612382d924ea203c936400f9dc2051c76e400d8052006c0158145001a004406a80d7001e050402a80010542435c7ec8f79003215e404080c8801f00a400d802b001a003c0128017002200047cd904300a20fbc2bc8d6920c21dec3d6809508a207d437b80cf25c1006e006800f004a005c01480110036008c0008073007e43e486b90150af2015c06a80d71fb23de46b4822f0102009c3bd858b0f5a036c44f8094807f00040a39003200215e402b80d51f160fbc6b4901b0ef61eb404a845108a604bc03586f7055a0574970402381c2000403c807300fa496c93f80530d3648bc03080a504d61af438e802d04f9006e08c800d001e009400b8029004600440008f211a3a3cdc1268f13015a051c2aa8057007e081402980a502b20e8434d83530896113421e801b266e3cec023931b1e7e02ec1518018808f4f441c286b50b6e0f8c193825b09f2554c67d402f8b82549a006c00d0656078413b400d801a4242015d049028243e200cc5790bf5005e014800f0022005c1268f371a3a008c0a281471e823bbc32d805302b200fc917844b1e7a0fbc00c8ede802f00a40528001030a01f406a80eb005600bc08c80170c1a0106768803d99460b2458640178002001c03e80d5005e19ec0748017260e05bc0ac80a5001e008c2c682e109a20ecc330819b282900be0528001030a05e401e858d04d64a040a5802f158100f6000818500770ad408781008057000403e80a5005600ec161402b8002001c0b781590052003c011802b0472105c01e843f24b6010435b86bf07820d64095403d882e061c0c2801701c2049c1a990c505c211da015c00100fa02940158127058500ae06a8001005202940c2800f004610fc92d803d01060ab435f804101160f041df824300550106000800702de056426882f301f500f6000805300f248bc03e8007030e131c20e80fb05d60b7472e858c8077000406b800702de01e40c2802902fe0afc24182d5087e131c20e86bf01f6154c3478203005718e423a4029801e00c4012c0071e81008e000815702aa10fc68d401f8062002a007c067212204f4033800f001600c40a2400f8286019c029800f006a1aac810400f80a6050c0a480110096019c000803102b205bc12690f9202a39e473b8555007e1a6c1d0844d087a0d4c225800f003e18ec32e865b2282450c01281311aa2081c92890d6803f451421282791cee43e400d931b266e451c11c91410cd604bca77854b0d0e0a7c7ec90d7103218dc027400f80a605240a18031202a1a6c0708e771cf243e40b78159014a00042d4801b0e3a4cdc8a08811004a003c098828d0d6a096c03a890f020a17641a08296803700b42dd84de8033022474940118032004479581492235006601891268023001c018911b0022448c0298141028e4154805844d074100460a9800d223a151c8758001219e49dc8f888030c6e354c06a8fce801b0ecc0004009a322462c16694a524c62f9a001c65b214500060048003000200c40038010801300046b2801a800700640048555000200ec2cf80df086a03d40cb80030b8e06bc32e819b0086001c05e84d08007006400480a50aaa000401d859f01be07640548443086a03d40cb92d10912000c6df802300520364a798225016200c405f84d123d652e41dc800d0c1a046402f812f025a039c0be82b109e21a8c00f40298166546a011cd4703ce234a001c0010062006400480a5004600040ec80a9000e198c001802901a602e487b82111eed00a600c86630002002401d801903b200ac07a85550b3e037c00380d9086a4b64004801900020764054806f1ce1008e00080310aaa0064000800903b203d401182cf025e0032011c009003200040ec866300560d84221830d01ea014c00385550076167c06f843500460c840148d09007a021c2ec824104e900f606c92d905ce0bc412140298012006400081d90cc600ac2aa802301ea014c4bc80070076167c06f80a9086a4b4401480d925b201bc6ce8d7101ee0ed2011c019001200040ec8663005603d400385550076167c06f8435004600a406c92d905da0b7c6e4402981a6100a011c60d0aaa006400080090076167c06f81d9015210d407a819709123424a6e826f0d461b146e4928105be0b6408c84d1017e0ee45ba84f1003f13640af4009803200049c9851d00620024331857b03d24be2004d50d29fe0024023800102da00c4253808500b2119c006401980324e4c28e85668033029400081d90032486c018929700190066000847d01ea10d402c801f08860064018830c8033000423e80f5086a016400f83f700460b9c267869924021c7400c4023800203d402c8435067600a40b2800107ee07643888007001a036402293ff025d007e0cd8132803700c4006401981a6000400380d9048e03d441a800d0036018c00c401b80b200040038011255e198c0148e8f1ca23b2c3238be2800f001c02e800700364524ab9801b000e4524029800100f2010200dc007000201e402980d5003e00f400d8023074e0f9c0a3912e80470f9c1d390128037001c06a8053000201e47ef8023003e006c01e8f928047) (q (ReplayFast.packedGroup 6 0x1046698229005a2da412d849f02ea4022020c0010356010411182c5184d010600081ab00820b14614404185fa014c089800101ba35bc16284ad00fa2b1a01fc053000227444ec81ab005a088c136403b80320002009c001002600661a98a7e8027004c00ac3530001004e00983270006171c3d48a01002320cc09c919102d1000e00080110356070401d8cd1000200440e0803b14fe000c0d58021002a006400e9527002e00fc2e08b6c807f00ec0008003002200c400380a100420c3c0e08b6f020e2bc201dc003002200040d581c10062008418780150032007400380a105ae00e667582fd258a1d7441f82c10f4a2bdc634885916e9007617e8a9719b24b143a991912a4e339200cc003014a326c00880310032000200ac0030022014c00089eb00620062009c05313ad0046008805300020d4c4eb80390076005400e822300020d5c1aa81890022000c02982c113d627c44d9804d0166004a00ec0110006014c01f82e5003a4a2201fc01100a600fc020801d0fbd0106029809d13261bac063823c807f00040c480110006029402991d503fe25e201dc0110076014c4ef403b802a00e427c8151002200041aa800300a6549c209848d02421d843b1873308be0dbc00683e707c21e443678e391d36371c6bd864d025e1c042cc89ef1b9e04d201cc011006f014c4a5401d829a00041aa83570026362406b80d3003900ae0298029814a26f200ac053014a00444de4013829e4c7c1ef8d8907a21afca0d401180020d5c001814f014a005401480f900263ac41ef931f12ca086c1dc801114ca13e401b8039192200ec3a990fd005500ee0528a65232210449148c9f01fe313201bc0a514ca03e43e587d123221d7484290fd2a7a2edc5a593691875004600080131d62086c014801506a602940088037194205d4197403781f2029469587570f9e00da01cc413091a10b201bc36328de324a008c001002625940a7931f002a0d4c1ab80a500a6004411180ff0315004600080131d62053c1ef83b912ca4c7c014801506ae029400890fd0ea6462c651841128aa1bbc52986a3013d004600080131d62086c014801506a60294015919100222d44535802d210a0d349b48bbc8023005401480131d62086c015918b029e0f7c1dc80a508222854a2a86ef14a61a8c008402b814a1d4c6958ca1005a0aca009c02901f2005400180a5011e02cc0ad8753231600ac01b8013142a4f645a840378006005401480f90056023c0ad87532322034c06b800106aa02945328c9f24c64f546488119003b0cb406f801c80270c1c0018015005203e4015808f02b61d7441f875323160f5405180d700020d541a98357029e02943d28ca1006e09340f583630186004a01bc0d7029e00041a9802901f200dc0ac86d100060054015808f02b61d5c3e783d501a60d5c02983a5001a00e402184d101ca3e341f3900e807303e4052863f0c9a00e426f867d086210cc6518a670962045a01cc05302262a9a01bc001006a0e94081402b816602941118ca10f52326c2e88b4c805300041a980a5002a322a00ec1fb0002035c1ea90e707b5005600083530006029400a801d14fe0b5c96587550f3a2a5c0918a892a9e06240ff8a20803b0054000835300060074011c2c518760bf40528cfd121e33641f992cb0d422f8a00ec01505820b1416482fd00020d4c00e802300fa07c41d2800d00524b1466f8c5f184a13ec3ad83f3179d00a63a9875523161e74a71920d0c8e4fcc5c4402395de2ac43f292ca803b005400180a5005a02cc758871d0435005616082c5059200041a9800300a605dc111821b003a005416b88e119ca2a2457b8ceb003631a200ac00300020d4c16482c50582088c0bb821b003a4b2c3aa879d01f2014c01192fd152e0cdc54e8a09149a1af42e8882910b20052011c00300020d4c16482c50582088c0bb821b003a4b2c3aa879d05fa0294a718023096e125c487802799f6216435e8e81173d008e001800106a60b2416282c1044605dc10d801d25961d543ce82fd29c60c9c369954f04ae008c6828b87004b2fa401b8c408047000c000835305920b141608355044605dc10d801d01f2014c0268e6901663bac01c86a500221a7200ec05314fe33645778c5f184a337400dc859009900460008357029e02cc15c931f0249003e029894d1c9a26d2001c00106a6053c000835500061984333860d02b2061c01880eb0046003c1b78583074e037c008837b0392030427c841d09a24b641dc80d9017e0fea008c0eb004618340008185014a014c05c80d9011e02cc00e8011059207c457b401180a600040c281211b863b448c880fd19fe0a9c5c4400f8006199c0c3803101d619843068001030a0294126807d001e004409080408023000403e80a50c1a0b0c011818500223b4408c803a8023029402985c30592325a007c0030cce00c41268001029e035c98f843f12ca0f7c0398b5302b2035403e81870cc20d541ab818500a603441e682bf263211b491791cf26aa210c008813a8007006c00085a90166354406983af01d60f1431d83a5001a0ddc3e2874506aa167406f83b306ae014c01a81590cb6000c2b881b525b2039400783e9018a0f9c79981d521e5003e0a4800e803700041d780eb09f20ecc2d48357029e014c06c931f0036045402280af0b4d006e00083af01d6) (ReplayFast.packedGroup 6 0x3400989cd001e0b4400440138022001c001805301e5004600c8007800e029400980111935004e0038003014a3212008c007014a0f3c5a684010776029401687991941002e00284fb0c1e4f648c783bb0802211c006885e80130eec43a400780220b041628001001606ac00480a500a6006c01680170e3a001c11d8093204e00cc1f584bb245e044c055801323460ba200dc00300a600ec00d821902f6333200bc01105820b140058009014a000401680170e3a12ec049401b80a600ec0bd8b88802f00140168065004900461628001001606ac11180111882341435e87888023000c162800b0012001402980131bd6013400884b310b23072008c005064e0bf46db80110ab9004e00283270006553416082c5014a316c5fb92a50586173c32a400b8016004c00482fd014a1c740168005058a0b0400d803b1c89002e0048001000e005c00e803300160704010813e803b0004097801d0382008200ec007204e4cfc01a4017858a004c0048005005a006c00b95270ec21d549658688803700b405284ae802700240bb8015003a006c0098021800a0c9c16482c50082553400f850d0072238200fcaef184a21645b6401b803a0a7c00480150da6001400182c50036005ca938761232246543cd86810ba6095c01288311f02307200dc2c9000a014c4708af7003633aa00ec009002a001405282c11a6200fc682802f18d100560bb800300020694016822302ea07042178015025e007418785270b72043200ec00700a6044c47b401582ea00041118177067e138c010855b0221004e12480008013000c0098005058a30ec00487530eaa46443ce95270ba633940528001035633f448784b70446009a004c00500021bb400481fb035600543a98d3f082e008a00ac0030027460407782c518760b040528c75016e224c25b40098dda0294000801d0382004c5c0802d0e3a001c0048753230203bc81340098dda00148c8918b11620022009c003198e00140528d6717821d4c5f1945f121d00160028099006e000407581ab0091001654b801314fe000c01b80f9014a005452f855d000a328200ac01314fe00dc00192cb0eba20fc17e801f006e000c54e8a75005a005200fcdb714e9004e029894b0002070400980eb005a02640018a75152e005610c8a2080272a740cb80010382029407580130e3a05c427380150132000c16481630e12280a00ac001038203ac54b4013800207040758a970132000c009801514ee08645114015800207040758003002610ac0cb817702e202640298a010f5220fc07780f70e760b2441481c3002a007c1338a11079e290a00fc00100fa000c0e080eb0c0e03c40fe8f97019a155414340158006014c192954d141d004e0018a75002603bc2ae8a9c80272a7400081c101d6026400185cf1ef63ae43d4883f011e03dc39d82c9058220a400989fb147a01ec5134013800608840fc819313f1001601684e88007005400280a5003e328400980030b8e1ea407c8c8a803f000400f81890356088c00185f3002a00b436c8013000a029430f82b31916299c65185db21f9007e00185f3002a00b40098005014a007c111803119222d1c64390fd0ea6462c00280a5043d00c600280a514ce007c00a8005014a322c1118013000a0294018401f802a004c00280a5003e322c6498a6700631b94651401f8062000c2f385f9000a0294152812f023a007a006c36f07ce0032009c02b000b001400980010087014c164824b12c5004e00280130033014c4f540058026001400c80030be600540118a968033000c2f985f9014a05dc0ba8111121d001600980030b8e014c0008005030a005467d84ef0f51001600185c70002001400c816106a601043d48a0101f204e4419810b19bd010667595270ec22efc66e4019800a004c00a801c800b00140008189014a1c740008189035607ec001865d003100160008189014a1c7400080d500fa06240d581fb0006171c021814f01d6196419384f907a60e9c1a4800d036a14dc00281731615006600185c7008600049cc81ad05ed004e02280190026000c2e38123008202cc0259247008d012e00c8001008a053c052863b0e3a024c029837c808b000416082c90032004c212863b0006171c02986d302ee01141938041016617ac1aa80470252258c4d9909903f214fc9968696808f0114193804100a6047c16082c501f24b2c3d48755004a1e740c0404580a60cdc07c894a8083014c08f804112f255344f84041884a03e421c87a904b62e1a01fc2c1014a31e497e8e23026d006600080030bf20064160803f02ee088c0ba8111035631a201fc2c1058a004c016805329f6048c01d83450f361e743aa92c5129627cc48589b28077096c12b8a2117122cbc59f83f31639006600185f90026014c01680190076005c4bc86e5171100ee0298a210246252c3cf90fc803311440bb8175022204bc1d4800a80270064009802d002a29fc00b8b6c804b009463c40198032004e009801519b900660008353005a00ec00c879b241a2db200cc041007e05d400186df003200c40ac918b287a000c2f386d10b8e010c00083d9083a001414d8af306f201f4483824c808300fc0ba802d0c76029424f403f8032004c000814f012600fc3f38cd0807f053c000809306a6334a00cc001003200041a980530226004c31d80a5007e))) (q (ReplayFast.packedGroup 4 0x2006c00900060b0416282c9001a002c00283270002001c0c280530082069c446800f0a1a007c62f400f8016003402980030002001c0c281a700120014020888d05820b245ba88e115ee2164634400d8002001c165818704960232005c0090002010c0034009801200ac0008007030a001400180a500a6239c6518c93066a0484aa8926301c63b4460487610ece00b418a8755232a212465091b71a563d8450086f11772152c3358524801300ac0008007030a001400180a500a606ac0658ca119460e140848c8b0dba34ac59e818a800f014c0048007005100260088007000a000c029800b0012272c4ef8f810ebe549a004c0a50012002c36c871d000e014c0088005064e00040fd81ab01260a2c25d84bd058a004caa68833058225e48c8918b1a7e26dc12991a30dd5002e0038053002200240028003001a48344bc802d139a002c4fa400d800e014c00880090f36462c006800b13e500360088007000a000c02993d9139d00260038053001200544f880090022001c0018053001a1e6c3ce9191232a3e04308400d800e014c0088005241a20a4007897880130014008800700a600249068979001a059c007c12903f2263a006c053000e00040d5822313e1002600081ab04460014001800700a613e4008879b0f3a46448e891951ba2) (q (ReplayFast.packedGroup 1 0x2b2c01e82ef161604244468af7005e2ac2005c00b001200040038185000a000c05282c9001a07ec0d5800f096600f457792cb02361d4a007c0070496) (ReplayFast.packedGroup 0 0x1001600240038185000a000c052805305920b1400789630966)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37531 : (runProg 6 (evenMask 217) (s37531,get4 s37531 0) p37531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h46 h60 h64 h72 h76 h79 h80 h83 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37531 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R (R Z7219 u83 83) u104 104),(R u1 Z7 1)⟩,⟨(R u93 Z1083 93),(R Z5198 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2033 39),Z5601,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2781,Z6394,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),(R Z4247 u79 79),(R (R Z7489 u83 83) u88 88),(R u1 Z195 1)⟩,⟨(R u28 Z1322 28),(R Z5296 u79 79),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2238,Z5719,Z2238,Z2238⟩,⟨Z2953,(R Z6612 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z491,Z4587,(R (R (R Z7666 u64 64) u88 88) u104 104),Z491⟩,⟨(R u29 Z1505 29),Z5410,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),(R Z5907 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3259,(R Z6778 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5103,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5503 u60 60) u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2612 113),Z6150,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3531,Z7017,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R (R Z7271 u64 64) u104 104),(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5219 u60 60) u79 79) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2128 109),Z5632,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,(R Z6434 u83 83),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4358 u60 60) u124 124),Z7534,(R u72 Z276 72)⟩,⟨(R u28 Z1368 28),(R Z5312 u79 79),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2273,(R (R Z5750 u60 60) u124 124),Z2273,Z2273⟩,⟨(R Z2998 u124 124),Z6640,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4691,(R Z7772 u104 104),(R u12 Z519 12)⟩,⟨Z1552,Z5431,Z1552,Z1552⟩,⟨(R u49 Z2494 49),Z6004,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3315 u124 124),(R (R Z6821 u88 88) u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z927,Z5123,Z927,Z927⟩,⟨(R Z1841 u34 34),Z5523,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨Z2664,(R Z6202 u104 104),Z2664,Z2664⟩,⟨Z3618,(R Z7067 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3880,(R Z7323 u83 83),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1194,(R Z5237 u79 79),Z1194,Z1194⟩,⟨Z2175,(R (R Z5650 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2844,(R Z6474 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z314,Z4449,(R (R Z7569 u83 83) u88 88),Z314⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5337 u60 60) u124 124),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2319 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3046 u124 124),Z6681,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5064 u79 79),(R Z7798 u104 104),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1594 93),Z5452,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6046,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3353,(R (R Z6862 u64 64) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z5154 u60 60) u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u109 Z1917 109),Z5547,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z6260,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3691,(R (R Z7106 u64 64) u83 83),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4175,(R Z7373 u104 104),(R u65 Z127 65)⟩,⟨(R Z1226 u8 8),(R Z5261 u79 79),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2213,Z5691,Z2213,Z2213⟩,⟨(R (R Z2889 u88 88) u104 104),Z6582,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4507,(R Z7614 u83 83),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5381,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z5852,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3198,Z6741,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z708 80),Z5084,Z7821,(R u80 Z708 80)⟩,⟨(R u98 Z1756 98),Z5477,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2557 113),(R Z6100 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R Z6951 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u28 Z1007 28),Z5181,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u39 Z1978 39),Z5580,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2762,(R Z6352 u83 83),Z2762,Z2762⟩,⟨Z3737,Z7152,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R (R Z7237 u64 64) u88 88),(R u65 Z19 65)⟩,⟨Z1101,(R (R (R Z5205 u60 60) u79 79) u124 124),Z1101,Z1101⟩,⟨Z2042,(R (R Z5605 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2785,(R (R Z6402 u83 83) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),Z4262,(R Z7495 u83 83),(R u65 Z233 65)⟩,⟨Z1342,(R (R (R Z5300 u60 60) u79 79) u124 124),Z1342,Z1342⟩,⟨Z2242,Z5734,Z2242,Z2242⟩,⟨Z2978,(R Z6620 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z503,(R (R Z4611 u60 60) u124 124),(R Z7671 u88 88),Z503⟩,⟨(R u29 Z1509 29),Z5414,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5966,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3292,Z6799,Z3292,Z3292⟩⟩,⟨⟨Z883,Z5109,Z883,Z883⟩,⟨Z1818,(R (R Z5507 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2628,Z6164,Z2628,Z2628⟩,⟨Z3546,Z7039,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3855,Z7278,(R u1 Z41 1)⟩,⟨Z1146,(R Z5223 u79 79),Z1146,Z1146⟩,⟨Z2152,Z5637,Z2152,Z2152⟩,⟨Z2822,(R Z6444 u83 83),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z284 72),Z4382,(R Z7540 u104 104),(R u72 Z284 72)⟩,⟨Z1380,Z5318,Z1380,Z1380⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5771 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3015,(R Z6651 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z558,Z4719,Z7776,Z558⟩,⟨(R u29 Z1557 29),Z5437,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2504 49),Z6012,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3319,(R (R Z6828 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z932,Z5127,Z932,Z932⟩,⟨Z1852,(R (R Z5529 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2673,Z6214,Z2673,Z2673⟩,⟨Z3644,(R Z7087 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R (R Z7335 u88 88) u104 104),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),(R Z5242 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u98 Z2179 98),Z5657,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2852,(R Z6482 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4459 u60 60) u124 124),(R (R Z7574 u83 83) u88 88),(R Z321 u8 8)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5347,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2323 109),Z5812,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3050 u124 124),Z6696,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5069 u79 79),(R (R Z7802 u64 64) u104 104),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u80 Z1648 80),Z5459,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2526 49),(R Z6056 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,(R Z6868 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z995,Z5161,Z995,Z995⟩,⟨Z1940,(R (R Z5556 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2742,Z6268,Z2742,Z2742⟩,⟨Z3706,(R Z7114 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4187,Z7378,(R u12 Z150 12)⟩,⟨Z1278,(R Z5266 u79 79),Z1278,Z1278⟩,⟨Z2220,(R (R Z5695 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2893,Z6590,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4542 u60 60) u124 124),(R (R Z7629 u64 64) u83 83),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z5389,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z5859,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3208,Z6748,Z3208,Z3208⟩⟩,⟨⟨(R Z747 u16 16),Z5089,(R Z7826 u64 64),(R Z747 u16 16)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5488,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2577 49),(R Z6118 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3467,(R Z6973 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z1036 u83 83) u88 88) u92 92),Z5186,(R (R (R Z1036 u83 83) u88 88) u92 92),(R (R (R Z1036 u83 83) u88 88) u92 92)⟩,⟨(R u39 Z1987 39),(R (R Z5584 u60 60) u124 124),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2769,Z6368,Z2769,Z2769⟩,⟨Z3756,(R Z7157 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7262,(R u65 Z24 65)⟩,⟨Z1111,(R Z5209 u79 79),Z1111,Z1111⟩,⟨Z2083,(R (R Z5614 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2796,(R (R Z6418 u83 83) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z255,Z4314,(R (R Z7504 u88 88) u104 104),Z255⟩,⟨Z1353,(R (R (R Z5304 u60 60) u79 79) u124 124),Z1353,Z1353⟩,⟨(R u12 Z2249 12),Z5739,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2990,(R (R Z6627 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u76 76),Z4659,(R (R Z7677 u64 64) u88 88),(R Z507 u76 76)⟩,⟨(R u93 Z1529 93),Z5418,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2471 80),(R Z5980 u83 83),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3299,(R (R Z6806 u83 83) u88 88),Z3299,Z3299⟩⟩,⟨⟨Z907,Z5113,Z907,Z907⟩,⟨Z1826,Z5515,Z1826,Z1826⟩,⟨(R Z2649 u60 60),Z6178,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3561,Z7050,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7285,(R u65 Z63 65)⟩,⟨Z1155,(R Z5229 u79 79),Z1155,Z1155⟩,⟨(R (R Z2161 u34 34) u46 46),Z5642,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z2835,(R Z6460 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4410 u60 60) u124 124),(R Z7544 u104 104),(R u72 Z288 72)⟩,⟨(R (R Z1408 u83 83) u92 92),(R (R Z5324 u60 60) u124 124),(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R u45 Z2306 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3023 u60 60),Z6658,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4727 u60 60) u124 124),Z7783,(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),Z5441,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6020,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3331,Z6851,Z3331,Z3331⟩⟩,⟨⟨Z953,Z5133,Z953,Z953⟩,⟨(R u98 Z1859 98),Z5535,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2678 u124 124),Z6228,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3652,Z7091,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,(R Z7341 u88 88),(R u1 Z101 1)⟩,⟨Z1205,(R Z5246 u79 79),Z1205,Z1205⟩,⟨Z2189,Z5661,Z2189,Z2189⟩,⟨(R Z2861 u64 64),(R (R Z6490 u64 64) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z4469,(R Z7598 u83 83),(R u72 Z380 72)⟩,⟨(R u29 Z1474 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6706 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5073,(R Z7808 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5463,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6074,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,Z6875,Z3434,Z3434⟩⟩,⟨⟨Z999,Z5172,Z999,Z999⟩,⟨(R (R Z1950 u34 34) u46 46),Z5571,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨Z2749,Z6278,Z2749,Z2749⟩,⟨Z3715,Z7138,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4203 u79 79),Z7384,(R u72 Z173 72)⟩,⟨(R u93 Z1292 93),(R Z5280 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,Z5700,Z2224,Z2224⟩,⟨(R u113 Z2921 113),(R Z6598 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4555,(R Z7655 u88 88),(R u12 Z460 12)⟩,⟨(R u93 Z1496 93),Z5401,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5864,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3234 u64 64),Z6757,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5095,(R Z7836 u64 64),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u39 Z1770 39),Z5493,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2587 49),Z6134,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3495,(R (R Z6981 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z1040 u83 83) u88 88) u92 92),(R (R Z5190 u60 60) u124 124),(R (R (R Z1040 u83 83) u88 88) u92 92),(R (R (R Z1040 u83 83) u88 88) u92 92)⟩,⟨(R u39 Z1998 39),Z5592,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2773,Z6376,Z2773,Z2773⟩,⟨Z3761,(R Z7180 u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,(R Z7267 u104 104),(R u65 Z29 65)⟩,⟨Z1119,(R Z5215 u79 79),Z1119,Z1119⟩,⟨(R u109 Z2115 109),Z5620,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2803 39),(R Z6426 u83 83),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z269 u8 8),Z4342,(R (R Z7511 u64 64) u88 88),(R Z269 u8 8)⟩,⟨(R Z1357 u92 92),(R Z5308 u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u12 Z2257 12),(R (R Z5744 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2994 u124 124),Z6634,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4671,(R (R Z7684 u64 64) u88 88),Z512⟩,⟨(R u93 Z1533 93),Z5425,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),Z5996,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3306,(R Z6813 u83 83),Z3306,Z3306⟩⟩,⟨⟨Z923,Z5117,Z923,Z923⟩,⟨Z1836,Z5519,Z1836,Z1836⟩,⟨(R Z2653 u60 60),(R Z6186 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3613,Z7059,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R Z7312 u104 104),(R u65 Z67 65)⟩,⟨Z1165,(R Z5233 u79 79),Z1165,Z1165⟩,⟨Z2166,Z5646,Z2166,Z2166⟩,⟨(R Z2839 u103 103),(R Z6467 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z292,Z4430,(R Z7551 u64 64),Z292⟩,⟨(R Z1412 u83 83),Z5329,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2315 109),Z5797,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z6666,Z3042,Z3042⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5059 u79 79),(R Z7790 u64 64),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1581 93),Z5448,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z6028 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R Z6857 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z960,Z5139,Z960,Z960⟩,⟨Z1871,(R (R Z5539 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R Z6244 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3677,(R (R Z7095 u83 83) u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,Z7364,(R u65 Z115 65)⟩,⟨Z1214,(R Z5254 u79 79),Z1214,Z1214⟩,⟨Z2203,Z5675,Z2203,Z2203⟩,⟨Z2868,Z6574,Z2868,Z2868⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4491,(R (R Z7606 u83 83) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1484 93),Z5372,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3158,Z6726,Z3158,Z3158⟩⟩,⟨⟨Z671,Z5077,(R (R Z7816 u64 64) u104 104),Z671⟩,⟨(R u98 Z1752 98),Z5469,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2553 113),Z6086,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,(R Z6882 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u28 Z1003 28),Z5176,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u98 Z1967 98),Z5576,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2753,Z6288,Z2753,Z2753⟩,⟨Z3721,(R Z7145 u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4239 u79 79),(R Z7391 u64 64),(R u72 Z180 72)⟩,⟨Z1307,(R Z5284 u79 79),Z1307,Z1307⟩,⟨Z2233,(R (R Z5705 u60 60) u124 124),Z2233,Z2233⟩,⟨(R u113 Z2939 113),(R Z6604 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4575,(R (R Z7660 u88 88) u104 104),(R u12 Z472 12)⟩,⟨(R u29 Z1501 29),Z5406,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5868,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3245,Z6770,Z3245,Z3245⟩⟩,⟨⟨Z830,(R (R Z5099 u60 60) u124 124),Z7846,Z830⟩,⟨Z1799,Z5499,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6142,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3503,(R Z7009 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5194 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2002 39),Z5596,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2777,Z6386,Z2777,Z2777⟩,⟨Z3765,(R Z7203 u88 88),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R (R Z7230 u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R u93 Z1088 93),(R Z5199 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z2035 39),Z5602,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2782,Z6396,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z201 1),(R Z4251 u79 79),(R Z7492 u83 83),(R u1 Z201 1)⟩,⟨(R u28 Z1323 28),(R Z5297 u79 79),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2239,Z5721,Z2239,Z2239⟩,⟨Z2964,(R Z6614 u104 104),Z2964,Z2964⟩⟩,⟨⟨Z492,Z4595,(R Z7667 u88 88),Z492⟩,⟨(R u29 Z1506 29),Z5411,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z5954,Z2435,Z2435⟩,⟨Z3260,(R Z6793 u83 83),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5104,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5504,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z6154,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3540,Z7022,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,Z7274,(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),(R Z5220 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2133 u97 97),Z5633,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2817,(R Z6436 u83 83),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z277 72),Z4367,Z7535,(R u72 Z277 72)⟩,⟨(R u28 Z1369 28),Z5313,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2279,(R (R Z5751 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2999,Z6648,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4699 u60 60) u124 124),(R Z7773 u104 104),(R u12 Z522 12)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6006,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3316 u124 124),(R Z6822 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z929,(R (R Z5124 u60 60) u124 124),Z929,Z929⟩,⟨(R u98 Z1846 98),Z5526,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2666,(R Z6204 u104 104),Z2666,Z2666⟩,⟨Z3619,(R Z7082 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R (R Z7324 u83 83) u104 104),Z88⟩,⟨(R (R Z1195 u83 83) u88 88),(R Z5238 u79 79),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u98 Z2176 98),(R (R Z5651 u60 60) u124 124),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2846,(R Z6476 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u39 Z315 39),Z4450,(R (R (R Z7570 u83 83) u88 88) u104 104),(R u39 Z315 39)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5339,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2320 109),Z5809,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3047 u124 124),Z6683,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5066 u79 79),(R Z7799 u104 104),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨Z2522,(R Z6050 u83 83),Z2522,Z2522⟩,⟨Z3357,Z6863,Z3357,Z3357⟩⟩,⟨⟨Z992,Z5156,Z992,Z992⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5548 u60 60) u124 124),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2726 113),(R Z6262 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3694,(R (R Z7110 u88 88) u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4178 u60 60) u124 124),(R Z7375 u104 104),(R u65 Z129 65)⟩,⟨(R Z1227 u8 8),(R Z5262 u79 79),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2214,Z5692,Z2214,Z2214⟩,⟨(R (R Z2890 u88 88) u104 104),Z6584,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4511,(R Z7618 u83 83),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5385,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3205,Z6743,Z3205,Z3205⟩⟩,⟨⟨Z722,(R (R Z5085 u60 60) u124 124),(R Z7822 u64 64),Z722⟩,⟨(R u98 Z1757 98),(R (R Z5478 u60 60) u124 124),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6106,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3463,Z6952,Z3463,Z3463⟩⟩,⟨⟨Z1008,Z5182,Z1008,Z1008⟩,⟨(R u39 Z1980 39),(R (R Z5581 u60 60) u124 124),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2763,(R Z6354 u88 88),Z2763,Z2763⟩,⟨Z3738,Z7153,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7257 u104 104),(R u65 Z20 65)⟩,⟨Z1105,(R Z5206 u79 79),Z1105,Z1105⟩,⟨Z2044,Z5606,Z2044,Z2044⟩,⟨Z2786,(R (R Z6404 u83 83) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z239 65),Z4274,(R Z7496 u83 83),(R u65 Z239 65)⟩,⟨Z1343,(R Z5301 u79 79),Z1343,Z1343⟩,⟨Z2243,(R (R Z5735 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2979,(R Z6622 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z504,Z4615,(R (R Z7672 u64 64) u88 88),Z504⟩,⟨(R u29 Z1510 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5974,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3293,Z6800,Z3293,Z3293⟩⟩,⟨⟨Z894,Z5110,Z894,Z894⟩,⟨Z1823,Z5508,Z1823,Z1823⟩,⟨Z2640,(R Z6166 u64 64),Z2640,Z2640⟩,⟨Z3547,(R Z7045 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3857,Z7280,(R u1 Z43 1)⟩,⟨(R Z1147 u88 88),(R Z5224 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2157 u34 34) u46 46),Z5638,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z2828,(R (R Z6446 u64 64) u83 83),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z285 72),Z4383,(R Z7541 u104 104),(R u72 Z285 72)⟩,⟨Z1402,Z5321,Z1402,Z1402⟩,⟨(R (R Z2294 u76 76) u124 124),Z5775,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3016,(R Z6652 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4722 u60 60) u124 124),Z7777,(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z5438,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6014,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,(R Z6848 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z933,Z5128,Z933,Z933⟩,⟨Z1853,Z5530,Z1853,Z1853⟩,⟨(R Z2675 u124 124),Z6216,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3645,Z7088,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3923,(R Z7336 u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z5243 u79 79),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u98 Z2180 98),Z5658,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2853,(R Z6484 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z329 72),Z4462,(R (R Z7575 u83 83) u88 88),(R u72 Z329 72)⟩,⟨(R u29 Z1468 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R Z6698 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R (R Z5070 u60 60) u79 79) u124 124),(R Z7803 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5460,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2527 49),Z6066,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z6869,Z3375,Z3375⟩⟩,⟨⟨Z996,(R (R Z5162 u60 60) u124 124),Z996,Z996⟩,⟨(R (R Z1945 u34 34) u46 46),Z5557,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨Z2743,Z6270,Z2743,Z2743⟩,⟨Z3707,(R Z7116 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4195 u79 79),Z7379,(R u12 Z156 12)⟩,⟨(R u93 Z1281 93),(R Z5267 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2221,Z5696,Z2221,Z2221⟩,⟨(R u49 Z2895 49),Z6592,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4543 u60 60) u124 124),(R (R Z7652 u88 88) u104 104),(R u65 Z452 65)⟩,⟨(R u93 Z1493 93),Z5398,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5860 u60 60) u124 124),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3209,(R Z6752 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z748 u16 16),Z5090,(R Z7829 u64 64),(R Z748 u16 16)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5489,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2578 49),(R Z6120 u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3488,(R (R Z6974 u88 88) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z1037 u83 83) u88 88) u92 92),(R (R Z5187 u60 60) u124 124),(R (R (R Z1037 u83 83) u88 88) u92 92),(R (R (R Z1037 u83 83) u88 88) u92 92)⟩,⟨(R u39 Z1990 39),(R (R Z5585 u60 60) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2770,(R Z6370 u104 104),Z2770,Z2770⟩,⟨Z3758,(R Z7162 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7264 u64 64),(R u65 Z25 65)⟩,⟨Z1112,(R Z5210 u79 79),Z1112,Z1112⟩,⟨(R u45 Z2084 45),Z5615,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2797 39),(R (R Z6420 u83 83) u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z256,Z4318,(R Z7505 u88 88),Z256⟩,⟨(R Z1354 u92 92),(R Z5305 u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u12 Z2251 12),(R (R Z5740 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2991,(R (R Z6628 u64 64) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4661 u60 60) u124 124),(R Z7678 u88 88),(R Z508 u76 76)⟩,⟨(R u93 Z1530 93),Z5419,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2474 80),(R Z5982 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3300,(R (R Z6810 u83 83) u104 104),Z3300,Z3300⟩⟩,⟨⟨Z920,Z5114,Z920,Z920⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨(R Z2650 u60 60),Z6180,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3589,(R Z7052 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R Z7286 u64 64),(R u65 Z64 65)⟩,⟨Z1158,(R Z5230 u79 79),Z1158,Z1158⟩,⟨(R (R Z2162 u34 34) u46 46),Z5643,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R Z2836 u103 103),(R (R Z6462 u88 88) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z289 72),Z4419,(R (R Z7545 u64 64) u104 104),(R u72 Z289 72)⟩,⟨(R Z1409 u92 92),Z5326,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5785,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3037,Z6660,Z3037,Z3037⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4731,Z7785,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),Z5442,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z6022,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,Z6852,Z3333,Z3333⟩⟩,⟨⟨Z957,(R (R Z5135 u60 60) u124 124),Z957,Z957⟩,⟨(R u98 Z1860 98),Z5536,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2679 u124 124),(R Z6232 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3671,Z7092,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4133,(R (R Z7342 u64 64) u88 88),(R u1 Z102 1)⟩,⟨Z1206,(R Z5247 u79 79),Z1206,Z1206⟩,⟨Z2197,Z5668,Z2197,Z2197⟩,⟨(R Z2864 u64 64),(R (R Z6492 u64 64) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4470,(R Z7599 u83 83),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1475 29),Z5361,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),Z5841,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6708 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5074,(R Z7810 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u98 Z1749 98),Z5464,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2550 113),Z6078,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,Z6876,Z3451,Z3451⟩⟩,⟨⟨(R u28 Z1000 28),Z5173,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u98 Z1956 98),Z5573,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2750,Z6280,Z2750,Z2750⟩,⟨Z3716,Z7139,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4215 u79 79),Z7386,(R u72 Z174 72)⟩,⟨(R u93 Z1293 93),(R Z5281 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z5701,Z2225,Z2225⟩,⟨(R u113 Z2927 113),(R Z6599 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z465,Z4563,(R Z7656 u88 88),Z465⟩,⟨(R u93 Z1497 93),Z5402,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z5865,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),Z6759,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z819 80),Z5096,(R Z7839 u64 64),(R u80 Z819 80)⟩,⟨(R u39 Z1771 39),Z5495,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2588 49),Z6136,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,Z7002,Z3498,Z3498⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5191 u60 60) u124 124),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u39 Z1999 39),Z5593,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2774,Z6378,Z2774,Z2774⟩,⟨Z3762,Z7181,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3843,(R Z7268 u104 104),(R u65 Z31 65)⟩,⟨Z1128,(R Z5216 u79 79),Z1128,Z1128⟩,⟨(R u109 Z2116 109),Z5621,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u39 Z2804 39),(R Z6428 u83 83),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z270 u8 8),Z4347,(R Z7531 u104 104),(R Z270 u8 8)⟩,⟨Z1358,(R Z5309 u79 79),Z1358,Z1358⟩,⟨(R u12 Z2260 12),(R (R Z5747 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2995 u124 124),Z6635,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4681 u60 60) u124 124),(R Z7769 u104 104),(R u12 Z513 12)⟩,⟨(R u93 Z1534 93),Z5426,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z5998 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3311 u124 124),(R Z6814 u83 83),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z924,Z5118,Z924,Z924⟩,⟨Z1837,Z5520,Z1837,Z1837⟩,⟨(R Z2654 u60 60),(R Z6188 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3614,(R Z7060 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3877,Z7313,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1167,(R Z5234 u79 79),Z1167,Z1167⟩,⟨(R u98 Z2170 98),(R (R Z5647 u60 60) u124 124),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2840,(R Z6468 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z293,Z4435,Z7552,Z293⟩,⟨(R u28 Z1414 28),Z5330,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2316 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,Z6668,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z569 12),(R Z5060 u79 79),(R Z7793 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1583 93),Z5449,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6030,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R Z6858 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z962,Z5142,Z962,Z962⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5540,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),(R Z6246 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3680,(R (R Z7099 u83 83) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4162,(R Z7369 u64 64),(R u65 Z116 65)⟩,⟨Z1216,(R (R (R Z5255 u60 60) u79 79) u124 124),Z1216,Z1216⟩,⟨Z2205,(R (R Z5677 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2871,Z6576,Z2871,Z2871⟩⟩,⟨⟨Z406,(R (R Z4501 u60 60) u124 124),(R (R Z7608 u83 83) u104 104),Z406⟩,⟨(R u93 Z1485 93),Z5376,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z5848,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6730 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5081,(R (R Z7817 u64 64) u104 104),(R (R Z693 u16 16) u46 46)⟩,⟨(R u98 Z1753 98),(R (R Z5470 u60 60) u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6088,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3456,(R Z6883 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u28 Z1004 28),Z5177,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u98 Z1968 98),Z5577,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2754,(R Z6290 u64 64),Z2754,Z2754⟩,⟨Z3724,(R Z7146 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z183,(R (R (R Z4241 u60 60) u79 79) u124 124),(R Z7394 u64 64),Z183⟩,⟨Z1316,(R Z5292 u79 79),Z1316,Z1316⟩,⟨Z2235,(R (R Z5706 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2942,(R Z6606 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4577 u60 60) u124 124),(R (R Z7661 u88 88) u104 104),(R u12 Z475 12)⟩,⟨(R u29 Z1502 29),Z5407,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3246,(R Z6771 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5100,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R (R Z5500 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z6143,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R Z7011 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5195 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2003 39),Z5597,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2778,Z6388,Z2778,Z2778⟩,⟨Z3767,Z7206,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3794,(R Z7231 u88 88),(R u1 Z14 1)⟩,⟨Z1091,(R Z5201 u79 79),Z1091,Z1091⟩,⟨(R u39 Z2036 39),Z5603,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2783,(R Z6398 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z227 65),Z4254,(R (R Z7493 u83 83) u104 104),(R u65 Z227 65)⟩,⟨Z1327,(R Z5298 u79 79),Z1327,Z1327⟩,⟨Z2240,(R (R Z5722 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2965,(R Z6616 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z495,Z4599,(R Z7668 u88 88),Z495⟩,⟨(R u29 Z1507 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5958,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3261,(R Z6794 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5105,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1815 u97 97),Z5505,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2615 113),Z6156,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3542,(R Z7026 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3852,Z7275,(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),(R Z5221 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,(R (R Z5635 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2818,(R Z6440 u83 83),Z2818,Z2818⟩⟩,⟨⟨Z282,Z4369,(R Z7538 u64 64),Z282⟩,⟨(R u28 Z1370 28),Z5314,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5752,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3011,(R Z6649 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z531,(R (R Z4709 u60 60) u124 124),(R Z7774 u104 104),Z531⟩,⟨(R u29 Z1555 29),Z5434,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2500 49),Z6008,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3317,(R Z6823 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z930,Z5125,Z930,Z930⟩,⟨(R u98 Z1847 98),Z5527,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2667,Z6210,Z2667,Z2667⟩,⟨Z3620,(R Z7083 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R (R Z7331 u64 64) u83 83),(R u1 Z89 1)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z5240 u79 79),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u98 Z2177 98),Z5652,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2847,(R Z6478 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4457 u60 60) u124 124),(R (R Z7571 u83 83) u88 88),(R u39 Z318 39)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5342,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2321 109),Z5810,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3048 u124 124),Z6690,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z5067 u79 79),(R Z7800 u104 104),(R u12 Z580 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5455,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6052 u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩,⟨⟨Z993,Z5159,Z993,Z993⟩,⟨Z1924,Z5550,Z1924,Z1924⟩,⟨Z2731,(R Z6264 u104 104),Z2731,Z2731⟩,⟨Z3696,(R Z7111 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R Z4179 u60 60) u124 124),(R (R Z7376 u64 64) u104 104),(R Z139 u83 83)⟩,⟨Z1254,(R Z5264 u79 79),Z1254,Z1254⟩,⟨Z2217,Z5693,Z2217,Z2217⟩,⟨(R (R Z2891 u88 88) u104 104),Z6586,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4519,(R (R Z7622 u64 64) u83 83),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z5386,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3206,Z6744,Z3206,Z3206⟩⟩,⟨⟨Z741,Z5086,Z7823,Z741⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5479,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2575,Z6108,Z2575,Z2575⟩,⟨Z3464,Z6956,Z3464,Z3464⟩⟩,⟨⟨(R u28 Z1009 28),Z5183,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u39 Z1983 39),Z5582,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2764,(R Z6356 u88 88),Z2764,Z2764⟩,⟨Z3739,Z7154,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z7258,(R u65 Z21 65)⟩,⟨Z1107,(R Z5207 u79 79),Z1107,Z1107⟩,⟨Z2047,Z5607,Z2047,Z2047⟩,⟨Z2787,(R Z6414 u83 83),Z2787,Z2787⟩⟩,⟨⟨Z244,Z4297,(R (R Z7500 u64 64) u83 83),Z244⟩,⟨Z1350,(R Z5302 u79 79),Z1350,Z1350⟩,⟨(R u12 Z2246 12),Z5736,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2982,(R Z6624 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z505,Z4619,(R Z7673 u88 88),Z505⟩,⟨(R u93 Z1527 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5976,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3294,Z6801,Z3294,Z3294⟩⟩,⟨⟨Z904,Z5111,Z904,Z904⟩,⟨Z1824,Z5512,Z1824,Z1824⟩,⟨Z2644,(R Z6168 u64 64),Z2644,Z2644⟩,⟨Z3550,Z7048,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3861,(R Z7282 u64 64),(R Z61 u34 34)⟩,⟨Z1148,(R Z5226 u79 79),Z1148,Z1148⟩,⟨(R (R Z2158 u34 34) u46 46),Z5639,(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,⟨Z2831,(R (R Z6448 u64 64) u83 83),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z286 72),Z4395,(R Z7542 u104 104),(R u72 Z286 72)⟩,⟨Z1405,Z5322,Z1405,Z1405⟩,⟨(R u45 Z2302 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3017,Z6654,Z3017,Z3017⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4723 u60 60) u124 124),Z7778,(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1565 29),Z5439,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z6016,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z6849,Z3325,Z3325⟩⟩,⟨⟨Z934,Z5131,Z934,Z934⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨(R Z2676 u124 124),Z6220,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3649,Z7089,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4123 u79 79),(R Z7337 u88 88),(R u1 Z99 1)⟩,⟨Z1202,(R (R (R Z5244 u60 60) u79 79) u124 124),Z1202,Z1202⟩,⟨(R u98 Z2182 98),Z5659,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2856,(R Z6486 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z332 72),Z4463,(R (R (R Z7577 u64 64) u83 83) u88 88),(R u72 Z332 72)⟩,⟨(R u29 Z1470 29),Z5353,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6700 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z618,(R Z5071 u79 79),(R Z7804 u104 104),Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5461 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6068,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3378,(R Z6873 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u28 Z997 28),Z5163,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R (R Z1946 u34 34) u46 46),Z5558,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2746,Z6272,Z2746,Z2746⟩,⟨Z3708,(R (R Z7117 u64 64) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4199 u79 79),(R Z7382 u64 64),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),(R (R (R Z5274 u60 60) u79 79) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,Z5697,Z2222,Z2222⟩,⟨(R u49 Z2901 49),Z6594,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z455,Z4547,(R Z7653 u88 88),Z455⟩,⟨(R u93 Z1494 93),Z5399,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z6755,Z3211,Z3211⟩⟩,⟨⟨Z750,Z5092,Z7833,Z750⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5491 u60 60) u124 124),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2579 49),(R Z6122 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,(R Z6975 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z5188,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R u39 Z1993 39),Z5586,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2771,(R Z6372 u104 104),Z2771,Z2771⟩,⟨Z3759,Z7165,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7265 u104 104),(R u65 Z26 65)⟩,⟨Z1114,(R Z5211 u79 79),Z1114,Z1114⟩,⟨Z2107,Z5616,Z2107,Z2107⟩,⟨(R u39 Z2801 39),(R Z6422 u83 83),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z265,Z4330,(R Z7506 u88 88),Z265⟩,⟨(R Z1355 u92 92),(R Z5306 u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2253,Z5741,Z2253,Z2253⟩,⟨Z2992,Z6630,Z2992,Z2992⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4662 u60 60) u124 124),(R Z7680 u88 88),(R Z509 u76 76)⟩,⟨(R u93 Z1531 93),Z5420,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2477 80),(R Z5984 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3304,(R Z6811 u83 83),Z3304,Z3304⟩⟩,⟨⟨Z921,Z5115,Z921,Z921⟩,⟨Z1828,Z5517,Z1828,Z1828⟩,⟨Z2651,(R Z6182 u83 83),Z2651,Z2651⟩,⟨Z3591,Z7054,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3874,(R Z7308 u88 88),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1160,(R Z5231 u79 79),Z1160,Z1160⟩,⟨(R u98 Z2164 98),(R (R Z5644 u60 60) u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z2837 u103 103),(R (R Z6464 u88 88) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z290,Z4422,Z7546,Z290⟩,⟨(R (R Z1410 u83 83) u92 92),Z5327,(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z6662,Z3038,Z3038⟩⟩,⟨⟨(R Z564 u79 79),(R Z5057 u79 79),(R Z7786 u64 64),(R Z564 u79 79)⟩,⟨(R u29 Z1569 29),Z5443,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z6024,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3334,(R Z6855 u64 64),Z3334,Z3334⟩⟩,⟨⟨Z958,Z5136,Z958,Z958⟩,⟨Z1864,Z5537,Z1864,Z1864⟩,⟨(R Z2680 u124 124),Z6238,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3672,Z7093,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R Z7362 u104 104),(R u1 Z103 1)⟩,⟨Z1208,(R Z5251 u79 79),Z1208,Z1208⟩,⟨Z2198,(R (R Z5669 u60 60) u124 124),Z2198,Z2198⟩,⟨(R Z2866 u64 64),(R Z6570 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4479,(R (R Z7604 u64 64) u83 83),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1476 29),Z5362,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2357 109),Z5842,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5075,(R (R Z7811 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u98 Z1750 98),Z5466,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6080,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3452,(R Z6877 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z1001,Z5174,Z1001,Z1001⟩,⟨(R u98 Z1957 98),(R (R Z5574 u60 60) u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2751,Z6284,Z2751,Z2751⟩,⟨Z3718,Z7143,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z177,(R Z4219 u79 79),(R Z7387 u64 64),Z177⟩,⟨(R u93 Z1299 93),(R (R (R Z5282 u60 60) u79 79) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,(R (R Z5702 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u113 Z2933 113),(R Z6600 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z470 12),Z4567,(R Z7658 u88 88),(R u12 Z470 12)⟩,⟨(R u93 Z1498 93),Z5404,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,Z6760,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5097,Z7844,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u39 Z1772 39),(R (R Z5496 u60 60) u124 124),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2589 49),(R Z6138 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,Z7004,Z3500,Z3500⟩⟩,⟨⟨Z1042,Z5192,Z1042,Z1042⟩,⟨(R u39 Z2000 39),Z5594,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2775,Z6380,Z2775,Z2775⟩,⟨Z3763,Z7183,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3845,(R Z7269 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z1139,(R Z5217 u79 79),Z1139,Z1139⟩,⟨(R u109 Z2121 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,(R Z6430 u83 83),Z2805,Z2805⟩⟩,⟨⟨(R Z273 u8 8),Z4349,Z7532,(R Z273 u8 8)⟩,⟨(R Z1359 u92 92),(R (R (R Z5310 u60 60) u79 79) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2269,Z5748,Z2269,Z2269⟩,⟨(R Z2996 u124 124),Z6636,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4683 u60 60) u124 124),(R Z7770 u104 104),(R u12 Z517 12)⟩,⟨(R u93 Z1535 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),(R Z6000 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3312 u124 124),(R (R Z6817 u64 64) u83 83),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z925,Z5121,Z925,Z925⟩,⟨Z1838,Z5521,Z1838,Z1838⟩,⟨Z2660,Z6198,Z2660,Z2660⟩,⟨Z3615,Z7061,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R Z7319 u64 64),(R u65 Z69 65)⟩,⟨Z1172,(R Z5235 u79 79),Z1172,Z1172⟩,⟨(R u98 Z2171 98),Z5648,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2841,(R Z6470 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z298,Z4442,(R Z7556 u64 64),Z298⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5334,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2317 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R Z6672 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5061 u79 79),(R Z7795 u64 64),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1590 93),Z5450,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6034,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,(R Z6859 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z989,(R (R Z5145 u60 60) u124 124),Z989,Z989⟩,⟨(R u109 Z1905 109),Z5541,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R Z6248 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3682,(R Z7100 u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,(R Z7370 u104 104),(R u65 Z118 65)⟩,⟨Z1219,(R Z5256 u79 79),Z1219,Z1219⟩,⟨Z2209,Z5689,Z2209,Z2209⟩,⟨Z2877,Z6578,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4502 u60 60) u124 124),(R (R (R Z7611 u64 64) u83 83) u104 104),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5378,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6731,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5082,Z7818,(R (R Z694 u16 16) u46 46)⟩,⟨(R u98 Z1754 98),Z5474,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2555 113),Z6094,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,(R Z6931 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z1005,Z5179,Z1005,Z1005⟩,⟨(R u98 Z1969 98),(R (R Z5578 u60 60) u124 124),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2755,(R Z6292 u64 64),Z2755,Z2755⟩,⟨Z3733,(R Z7148 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z4242 u60 60) u79 79) u124 124),(R Z7396 u64 64),(R u72 Z186 72)⟩,⟨Z1317,(R Z5294 u79 79),Z1317,Z1317⟩,⟨Z2236,(R (R Z5714 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2946,(R Z6608 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z476,(R (R Z4579 u60 60) u124 124),(R (R Z7662 u88 88) u104 104),Z476⟩,⟨(R u29 Z1503 29),Z5408,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3254,Z6772,Z3254,Z3254⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5101,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1801,Z5501,Z1801,Z1801⟩,⟨(R u113 Z2603 113),Z6146,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R (R Z7015 u64 64) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5196 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2031 39),Z5598,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2779,Z6390,Z2779,Z2779⟩,⟨Z3771,(R Z7207 u104 104),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R Z7235 u88 88),(R u1 Z18 1)⟩,⟨Z1095,(R Z5204 u79 79),Z1095,Z1095⟩,⟨(R u39 Z2038 39),Z5604,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2784,(R Z6400 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z232 65),Z4258,(R Z7494 u83 83),(R u65 Z232 65)⟩,⟨Z1341,(R Z5299 u79 79),Z1341,Z1341⟩,⟨Z2241,Z5732,Z2241,Z2241⟩,⟨(R Z2970 u60 60),(R Z6618 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z502,(R (R Z4609 u60 60) u124 124),(R Z7669 u88 88),Z502⟩,⟨(R u29 Z1508 29),Z5413,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5962,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3263,(R Z6798 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5106,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5506 u60 60) u124 124),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2626 u83 83),Z6162,(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3545,Z7029,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7277 u64 64),(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),(R Z5222 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2140,Z5636,Z2140,Z2140⟩,⟨Z2820,(R Z6442 u83 83),Z2820,Z2820⟩⟩,⟨⟨Z283,Z4373,(R Z7539 u104 104),Z283⟩,⟨Z1376,Z5317,Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5758 u60 60) u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3012,(R Z6650 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z554,(R (R Z4711 u60 60) u124 124),(R (R Z7775 u64 64) u104 104),Z554⟩,⟨(R u29 Z1556 29),Z5436,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),Z6010,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,(R Z6825 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z931,Z5126,Z931,Z931⟩,⟨(R u98 Z1848 98),Z5528,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2670,Z6212,Z2670,Z2670⟩,⟨Z3642,Z7086,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R Z7334 u88 88),(R u1 Z90 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z5241 u79 79),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2178,Z5656,Z2178,Z2178⟩,⟨Z2850,(R Z6480 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4458 u60 60) u124 124),(R (R Z7572 u83 83) u88 88),(R u39 Z320 39)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5345,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2322 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3049 u124 124),Z6694,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5068 u79 79),(R Z7801 u104 104),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u80 Z1642 80),Z5458,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2524 49),(R Z6054 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z6865,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z994 28),Z5160,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1928,Z5552,Z1928,Z1928⟩,⟨Z2734,Z6267,Z2734,Z2734⟩,⟨Z3704,(R Z7112 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z141,Z4183,Z7377,Z141⟩,⟨(R u29 Z1255 29),(R (R (R Z5265 u60 60) u79 79) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2219,Z5694,Z2219,Z2219⟩,⟨(R (R Z2892 u88 88) u104 104),Z6588,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4541 u60 60) u124 124),(R Z7625 u83 83),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z5858,Z2382,Z2382⟩,⟨Z3207,(R Z6747 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z746 u16 16),Z5087,Z7825,(R Z746 u16 16)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5480,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2576 49),Z6114,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,(R Z6958 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1031,(R (R Z5184 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u39 Z1984 39),Z5583,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2768,Z6366,Z2768,Z2768⟩,⟨Z3741,Z7156,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z7260,(R u65 Z22 65)⟩,⟨Z1108,(R Z5208 u79 79),Z1108,Z1108⟩,⟨(R Z2056 u8 8),Z5611,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u39 Z2795 39),(R Z6416 u83 83),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z247,(R (R Z4302 u60 60) u124 124),(R Z7503 u88 88),Z247⟩,⟨Z1351,(R Z5303 u79 79),Z1351,Z1351⟩,⟨Z2247,Z5737,Z2247,Z2247⟩,⟨Z2989,(R (R Z6626 u64 64) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u76 76),Z4651,(R Z7674 u88 88),(R Z506 u76 76)⟩,⟨(R u93 Z1528 93),Z5417,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2468 80),(R Z5978 u83 83),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3298,(R Z6805 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z906,(R (R Z5112 u60 60) u124 124),Z906,Z906⟩,⟨Z1825,Z5514,Z1825,Z1825⟩,⟨Z2647,Z6172,Z2647,Z2647⟩,⟨Z3559,Z7049,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,Z7284,(R u65 Z62 65)⟩,⟨Z1154,(R Z5228 u79 79),Z1154,Z1154⟩,⟨(R Z2159 u46 46),(R (R Z5640 u60 60) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2834 u103 103),(R Z6458 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z287 72),Z4399,(R Z7543 u104 104),(R u72 Z287 72)⟩,⟨(R (R Z1407 u83 83) u92 92),Z5323,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u45 Z2303 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3018,Z6656,Z3018,Z3018⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4726 u60 60) u124 124),(R Z7781 u64 64),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z6018,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,Z6850,Z3327,Z3327⟩⟩,⟨⟨Z941,Z5132,Z941,Z941⟩,⟨(R u98 Z1858 98),Z5533,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2677,Z6224,Z2677,Z2677⟩,⟨Z3651,Z7090,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4125,(R Z7339 u88 88),(R u1 Z100 1)⟩,⟨Z1203,(R Z5245 u79 79),Z1203,Z1203⟩,⟨Z2185,(R (R Z5660 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2859,(R Z6488 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4467,(R (R Z7597 u83 83) u104 104),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1472 29),Z5357,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z5839,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6704,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5072 u79 79),(R (R Z7807 u64 64) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6070 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,Z6874,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z998 28),Z5164,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1948 u46 46),(R (R Z5569 u60 60) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2748,Z6274,Z2748,Z2748⟩,⟨Z3710,(R Z7137 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4202 u79 79),Z7383,(R Z164 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5279 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R (R Z5699 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u49 Z2907 49),Z6596,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z459,Z4551,(R Z7654 u88 88),Z459⟩,⟨(R u93 Z1495 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3232 u64 64),(R Z6756 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5093,Z7835,(R u80 (R u72 Z817 72) 80)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z6124 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3491,(R Z6979 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1039 u83 83) u92 92),Z5189,(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨(R u39 Z1996 39),Z5587,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2772,Z6374,Z2772,Z2772⟩,⟨Z3760,(R Z7169 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7266 u104 104),(R u65 Z28 65)⟩,⟨Z1117,(R Z5213 u79 79),Z1117,Z1117⟩,⟨(R u109 Z2110 109),Z5618,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2802,(R Z6424 u83 83),Z2802,Z2802⟩⟩,⟨⟨Z267,Z4334,(R Z7509 u88 88),Z267⟩,⟨(R Z1356 u92 92),(R (R (R Z5307 u60 60) u79 79) u124 124),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u12 Z2255 12),Z5742,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2993 u124 124),Z6632,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4663 u60 60) u124 124),(R (R Z7681 u64 64) u88 88),(R Z511 u76 76)⟩,⟨(R u93 Z1532 93),Z5422,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2480 80),Z5994,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3305,(R Z6812 u83 83),Z3305,Z3305⟩⟩,⟨⟨Z922,Z5116,Z922,Z922⟩,⟨Z1835,(R (R Z5518 u60 60) u124 124),Z1835,Z1835⟩,⟨(R Z2652 u60 60),(R Z6184 u83 83),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3594,(R Z7056 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,Z7311,(R u65 Z66 65)⟩,⟨Z1164,(R (R (R Z5232 u60 60) u79 79) u124 124),Z1164,Z1164⟩,⟨Z2165,Z5645,Z2165,Z2165⟩,⟨(R Z2838 u103 103),(R Z6466 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z291,Z4426,Z7547,Z291⟩,⟨(R (R Z1411 u83 83) u92 92),Z5328,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z6664,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z567 12),(R Z5058 u79 79),Z7789,(R u12 Z567 12)⟩,⟨(R u93 Z1580 93),Z5447,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R Z6026 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,(R Z6856 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z959,Z5137,Z959,Z959⟩,⟨(R Z1869 u104 104),Z5538,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2682 49),(R Z6242 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,(R Z7094 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,Z7363,(R u1 Z104 1)⟩,⟨Z1210,(R Z5253 u79 79),Z1210,Z1210⟩,⟨Z2199,Z5671,Z2199,Z2199⟩,⟨Z2867,(R Z6572 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4487,(R (R Z7605 u83 83) u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1483 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6724,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5076,(R (R Z7814 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u98 Z1751 98),Z5467,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2552 113),Z6082,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,(R Z6880 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z1002,(R (R Z5175 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1960,Z5575,Z1960,Z1960⟩,⟨Z2752,Z6286,Z2752,Z2752⟩,⟨Z3719,(R Z7144 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4227 u79 79),Z7390,(R u72 Z179 72)⟩,⟨Z1304,(R Z5283 u79 79),Z1304,Z1304⟩,⟨Z2231,Z5703,Z2231,Z2231⟩,⟨(R u113 Z2934 113),(R Z6602 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4574,(R (R Z7659 u64 64) u88 88),(R u12 Z471 12)⟩,⟨(R u93 Z1499 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5867 u60 60) u124 124),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3242,(R Z6763 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5098,(R Z7845 u64 64),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1789,Z5498,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z6140 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3501,(R Z7008 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5193 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2001 39),(R (R Z5595 u60 60) u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2776,Z6382,Z2776,Z2776⟩,⟨Z3764,(R Z7187 u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3847,(R Z7270 u104 104),Z35⟩,⟨Z1140,(R Z5218 u79 79),Z1140,Z1140⟩,⟨(R u109 Z2122 109),Z5623,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2807 39),(R Z6432 u83 83),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z275 72),Z4354,Z7533,(R u72 Z275 72)⟩,⟨Z1360,(R (R (R Z5311 u60 60) u79 79) u124 124),Z1360,Z1360⟩,⟨Z2270,Z5749,Z2270,Z2270⟩,⟨Z2997,Z6639,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z518 12),Z4687,(R Z7771 u104 104),(R u12 Z518 12)⟩,⟨(R u93 Z1536 93),Z5430,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2493 49),Z6002,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3313 u124 124),(R Z6820 u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z926,Z5122,Z926,Z926⟩,⟨(R Z1840 u34 34),Z5522,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2661,Z6200,Z2661,Z2661⟩,⟨Z3617,Z7066,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3879,(R (R Z7320 u83 83) u88 88),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1190,(R Z5236 u79 79),Z1190,Z1190⟩,⟨Z2174,Z5649,Z2174,Z2174⟩,⟨Z2843,(R Z6472 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z300,Z4447,Z7559,Z300⟩,⟨(R u28 Z1418 28),Z5336,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2318 109),Z5807,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,Z6676,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z574 12),(R Z5062 u79 79),(R Z7797 u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1592 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z6038,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z6861 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z990,Z5151,Z990,Z990⟩,⟨(R u109 Z1906 109),Z5545,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6258,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3684,(R Z7101 u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R Z7372 u104 104),(R u65 Z125 65)⟩,⟨(R Z1224 u8 8),(R Z5259 u79 79),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2211,(R (R Z5690 u60 60) u124 124),Z2211,Z2211⟩,⟨(R Z2887 u104 104),Z6580,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4503 u60 60) u124 124),(R Z7612 u83 83),(R u1 Z421 1)⟩,⟨(R u93 Z1487 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3195,(R Z6740 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5083,Z7819,(R (R Z695 u16 16) u46 46)⟩,⟨(R u98 Z1755 98),Z5476,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6096,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3460,Z6950,Z3460,Z3460⟩⟩,⟨⟨(R u28 Z1006 28),(R (R Z5180 u60 60) u124 124),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1974 u104 104),Z5579,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,(R Z6350 u83 83),Z2757,Z2757⟩,⟨Z3735,(R (R Z7151 u64 64) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z4243 u60 60) u79 79) u124 124),(R Z7397 u64 64),(R Z191 u76 76)⟩,⟨(R u28 Z1321 28),(R (R (R Z5295 u60 60) u79 79) u124 124),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2237,Z5716,Z2237,Z2237⟩,⟨Z2952,(R Z6610 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z478,Z4583,(R (R Z7663 u88 88) u104 104),Z478⟩,⟨(R u29 Z1504 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3258,Z6774,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5102,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5502,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),Z6148,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3527,Z7016,Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5197 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2032 39),Z5599,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2780,Z6392,Z2780,Z2780⟩,⟨Z3773,Z7210,Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37531 ok37531)
