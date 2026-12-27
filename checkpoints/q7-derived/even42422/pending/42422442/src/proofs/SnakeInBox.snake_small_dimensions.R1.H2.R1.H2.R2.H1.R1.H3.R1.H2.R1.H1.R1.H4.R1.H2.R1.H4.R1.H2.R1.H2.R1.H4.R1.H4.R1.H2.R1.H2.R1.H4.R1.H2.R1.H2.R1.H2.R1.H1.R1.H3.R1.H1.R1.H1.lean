import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s41428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 1107975676206186532) (lf 57349)) (node (lf 125906229502117) (lf 16644595832) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9150539922645040398388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 138004279394392) (lf 7986798663) (lf 7986798663))) (node (node (lf 13355901063) (lf 3473761) (lf 17181491270) (lf 13355901063)) (node (lf 24741897609229) (lf 6346436652957855711262) (lf 24741897609229) (lf 24741897609229)) (node (lf 122059750949006) (lf 123159530176596) (lf 122059750949006) (lf 122059750949006)) (node (lf 132507057823917) (lf 78074720927756) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671497359) (lf 1008895936393117712) (lf 140750642413636) (lf 10671497359)) (node (lf 134702859460773) (lf 7379481348182792060968) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151174) (lf 1130531059751780372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117027414004498644) (lf 675621313871790100) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429708439) (lf 1116991674574110772) (lf 14429708439) (lf 14429708439)) (node (lf 4362575925) (lf 7896071249239915102252) (lf 4362575925) (lf 4362575925)) (node (lf 53332555800657) (lf 2056280) (lf 53332555800657) (lf 53332555800657)) (node (lf 1157561459784024256) (lf 891795194289520662) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1597575) (lf 3359035) (lf 891803990382542886) (lf 1597575)) (node (lf 100616656707719) (lf 8855193839290336739344) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933166948361) (lf 8265042165009354391606) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 76974940848136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13490004103) (lf 3195245) (lf 134155988795496) (lf 13490004103)) (node (lf 1062952877763674252) (lf 6715398556030482104350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206729) (lf 1130493675550572552) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 127552744914956) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851340) (lf 1116999920575774750) (lf 1044949469739286608) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 8855256902879259574312) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 85222218203158) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775440087) (lf 9932570644) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10067542152) (lf 12215148598) (lf 10067542152) (lf 10067542152)) (node (lf 864796144030826654) (lf 9150548925446248644652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942183) (lf 138001997414456) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 1062931982679998486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 1044926379995103270) (lf 4630683653)) (node (lf 57727112241161) (lf 7822230214356251344912) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747652) (lf 7822320312737077985344) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915945) (lf 108860778528776) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 765696608578928779) (lf 3424633) (lf 140750642249784) (lf 765696608578928779)) (node (lf 131403384938639) (lf 100066161770526) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 1130531058946473992) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 738668410120208398) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 13087604776) (lf 9076897090125446414440) (lf 12013723795)) (node (lf 66524279136309) (lf 8265096200508301541416) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154291384394) (lf 1130537657895387172) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 66528440295481) (lf 1044916484390453268) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14966579343) (lf 963880284506996808) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 138001863344196) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 107763145932836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 16509747256) (lf 2617319431)) (node (lf 127554691563656) (lf 8265042144118633463824) (lf 127554691563656) (lf 127554691563656)) (node (lf 129757137731780) (lf 136352327729216) (lf 129757137731780) (lf 129757137731780)) (node (lf 9150666052579047833768) (lf 8560172030501967134728) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 17043571204107) (lf 878288798419763216) (lf 1108013059601662008) (lf 17043571204107)) (node (lf 16308953267) (lf 9150548917749667250206) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 85221681070094) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 114358739402766) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 810743601377476654) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 1044926383417786406) (lf 1843421) (lf 1843421)) (node (lf 140754200461544) (lf 7305658333195195957270) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1368227) (lf 14228676692) (lf 1368227) (lf 1368227)) (node (lf 15369543813) (lf 8264961099116549947444) (lf 15369543813) (lf 15369543813)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 1107975676205924388) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286727) (lf 3277107) (lf 1153049058962374692) (lf 286727)) (node (lf 8412526037914533249156) (lf 6715326490739862650896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 9150593965840568942644) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 138005219033176) (lf 16577798375) (lf 16577798375))) (node (node (lf 22541129293831) (lf 3162467) (lf 130855843250256) (lf 22541129293831)) (node (lf 11068532857727317475340) (lf 7895963155152276619294) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 6125057699778824273932) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 10939924496) (lf 8560226107782356140102) (lf 11745222795)) (node (lf 1098981675319574676) (lf 95668786282536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164759) (lf 1130493676490096662) (lf 135804116164759) (lf 135804116164759)) (node (lf 1103514964915290292) (lf 738671706507608084) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 13087703092) (lf 100615985488019) (lf 100615985488019)) (node (lf 499765) (lf 105564659515436) (lf 499765) (lf 499765)) (node (lf 1585320401457348688) (lf 16846258284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195139) (lf 7674737329858134196246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1062940778772758566) (lf 1335443)) (node (lf 127005338427527) (lf 6715389541134645952528) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874249) (lf 8855392018564662329398) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 666607517547266056) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13490004101) (lf 3285391) (lf 135255768875116) (lf 13490004101)) (node (lf 61026049810471) (lf 9150368773764572102686) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206673) (lf 16845438984) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695761) (lf 17181016076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956877) (lf 774711505823563816) (lf 9003056057440805912656) (lf 9731956877)) (node (lf 100617327796375) (lf 7896071247040891846696) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 1107970730551590934) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805189939383) (lf 9932832788) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 156134677839884) (lf 900827140743299136) (lf 156134677839884) (lf 156134677839884)) (node (lf 175926223011896) (lf 9150666019036560490540) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 127553751547960) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 9076843001849941131286) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 9003056034351061729318) (lf 11074084997)) (node (lf 57728185999369) (lf 7379517363785671557136) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747592) (lf 109964048269376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789388457) (lf 129751499767816) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3020038157) (lf 3219847) (lf 1098987168514752568) (lf 3020038157)) (node (lf 1071961176664260750) (lf 8855301933377975222302) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 1130538755527983112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587536) (lf 91268994875406) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 864785690750451747) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 9150548923247225389096) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 11141341222) (lf 1810587) (lf 1810587)) (node (lf 66528305946681) (lf 6125057705276382412822) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1843359) (lf 13422362691) (lf 1843359) (lf 1843359)) (node (lf 11953868501719538221060) (lf 7896161322331974303790) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315726437) (lf 1130534361507938372) (lf 7315726437) (lf 7315726437)) (node (lf 3211543) (lf 127554355527716) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764852231) (lf 3211609) (lf 13154058308) (lf 4764852231)) (node (lf 7181017131) (lf 7896161305839299887120) (lf 7181017131) (lf 7181017131)) (node (lf 129757137633420) (lf 8855401035659521736776) (lf 129757137633420) (lf 129757137633420)) (node (lf 7449960523) (lf 8560181037701221892104) (lf 7449960523) (lf 7449960523))) (node (node (lf 25840603750407) (lf 810737552788455440) (lf 140753461166136) (lf 25840603750407)) (node (lf 31339638579237) (lf 9150666011339979096094) (lf 31339638579237) (lf 31339638579237)) (node (lf 990909030104334484) (lf 140754333843470) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724918087124272316500) (lf 130851414065166) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 30238650327059) (lf 11677319203) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 7896017206044386557996) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 1130538757541249062) (lf 794719) (lf 794719)) (node (lf 25636552814) (lf 8707610882799672016918) (lf 25636552814) (lf 25636552814))) (node (node (lf 29140078370853) (lf 1117010368419266646) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664485213765386246) (lf 7896071253637961613364) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 140754334302278) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 8560172045895129923620) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 114360350015526) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 9150296708473952649232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 136351522422836) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1130537662458789992) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740061023700435124228) (lf 3342691) (lf 15570108504) (lf 9740061023700435124228)) (node (lf 130303739125925) (lf 92369580261406) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 136353804124246) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 738667310608580620) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745353871) (lf 774708756708950046) (lf 1044943972181147718) (lf 11745353871)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 16845553686) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 8560027921910960783380) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171532423) (lf 963870386754863158) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058221) (lf 9150485875051465343020) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 16846323828) (lf 17248821471) (lf 17248821471)) (node (lf 3285391) (lf 8781541974282720559126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3473729) (lf 7674737338654227218470) (lf 872488965)) (node (lf 8486322021408760414342) (lf 94567664025616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 8855401025763917086774) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 1153003977105915912) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13490266249) (lf 3482023) (lf 17181818990) (lf 13490266249)) (node (lf 1360147563759878182) (lf 7822230222052832739358) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 14027399313) (lf 1130511267736879112) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792527921232) (lf 6051207674188580175886) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114908697043081) (lf 864783498371137576) (lf 1153055658985029712) (lf 114908697043081)) (node (lf 135801968320663) (lf 105564391079976) (lf 135801968320663) (lf 135801968320663)) (node (lf 103972048137830297584173128) (lf 747687708499165220) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9150697582724241866934) (lf 17181081620) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1279072875734794252) (lf 1080969471201927232) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 17248559293) (lf 7379517380278345973806) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 135250333057080) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 7231871364596804927524) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13153894456) (lf 13221601413)) (node (lf 128104447402149) (lf 9150404794865009737744) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906513093) (lf 9150539929242110165056) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803273) (lf 17180983304) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731940491) (lf 3408255) (lf 1098992666072973368) (lf 9731940491)) (node (lf 3691421747) (lf 8855337962174994251806) (lf 3691421747) (lf 3691421747)) (node (lf 64327672078421) (lf 16845471756) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986913395) (lf 747675609374965774) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704425477) (lf 900827139401121836) (lf 5704425477) (lf 5704425477)) (node (lf 11511056563710617616424) (lf 123156577386536) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056403) (lf 882796796832153638) (lf 2056403) (lf 2056403)) (node (lf 141303956300021) (lf 7305649325995941199894) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1843393) (lf 1008922871206674467) (lf 1843393) (lf 1843393)) (node (lf 14295834821) (lf 8855401021365870575662) (lf 14295834821) (lf 14295834821)) (node (lf 7852630117) (lf 140754334285892) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 135250937036836) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 17181474884) (lf 9597689991)) (node (lf 11745468587) (lf 9150548910053085855760) (lf 11745468587) (lf 11745468587)) (node (lf 16040845521) (lf 9150593976835685220424) (lf 16040845521) (lf 16040845521)) (node (lf 1126030764565946538) (lf 1153035862943596552) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 9961448981879765196810) (lf 864770297789153296) (lf 7674737355146901635140) (lf 9961448981879765196810)) (node (lf 64325255864341) (lf 6715389554328785485864) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 1130494775867523092) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724918087123332661300) (lf 1044913185855307790) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10256777031044682629126) (lf 864790088797028387) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466539) (lf 98967589650476) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 2056248) (lf 778271) (lf 778271)) (node (lf 141303956250849) (lf 114359276273686) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 88255274414891845003001860) (lf 14362894422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 105565196386356) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 1130531063778312272) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1153029267752779812) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 130853024677926) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 6715371526736136437776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 8855301946572114755638) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 140754334629998) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205152083120300038) (lf 3260777) (lf 16509747288) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 7822194193255813709854) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712329) (lf 136355548954736) (lf 1712329) (lf 1712329)) (node (lf 16175194287) (lf 9395699724) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361898509) (lf 900827138461597726) (lf 9076843028238220197958) (lf 44531361898509)) (node (lf 65424767508503) (lf 98967321215016) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553853078) (lf 1130511268676403222) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 7674593213570546450452) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237141) (lf 1080971125167358006) (lf 1237141) (lf 1237141)) (node (lf 12953575583) (lf 8855392013067104190508) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 2097403) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 8560226081394077073430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 936839987864404006) (lf 1409392645)) (node (lf 22542605918217) (lf 9150368766067990708240) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 123157516910646) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 7305658325498614562824) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033271307) (lf 3252619) (lf 891820483057057848) (lf 5033271307)) (node (lf 131403384971431) (lf 98966650126366) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178546321) (lf 1130517864806744072) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 90169483231246) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 954870334661230632) (lf 140753461166168) (lf 1543675923)) (node (lf 1107986125593821334) (lf 8855337967672552390696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691900407449987498056) (lf 137999715598372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440393833) (lf 891794095985967124) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 157236471259150) (lf 12885450816) (lf 157236471259150) (lf 157236471259150)) (node (lf 581699) (lf 7822284274044454305838) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1130512371275055172) (lf 1892515) (lf 1892515)) (node (lf 3326223) (lf 9002758795676143108132) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7231862348606289805445) (lf 3260753) (lf 15570108472) (lf 7231862348606289805445)) (node (lf 127554691580068) (lf 9150449830861283524624) (lf 127554691580068) (lf 127554691580068)) (node (lf 15906513037) (lf 117660629778496) (lf 15906513037) (lf 15906513037)) (node (lf 9150666052579048063176) (lf 140746615619592) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11611021453) (lf 3539327) (lf 134148203937848) (lf 11611021453)) (node (lf 12282405043) (lf 8855392005370522796062) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 747682759824424974) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 9076545759876487626766) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 11543085091) (lf 14295408787) (lf 14295408787)) (node (lf 499755) (lf 7379481350381815316524) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 936839992360697894) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315284712) (lf 9002749780780306956310) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 319523) (lf 1117009268907638868) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 131953073193006) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 138001997561926) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 90165859516452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 129755660517446) (lf 10134610055)) (node (lf 15772016811) (lf 123154966773776) (lf 15772016811) (lf 15772016811)) (node (lf 14966907023) (lf 136352864600136) (lf 14966907023) (lf 14966907023)) (node (lf 16175177963) (lf 140746615881736) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956875) (lf 900827137522073616) (lf 936856480538820676) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 8264916056523206393896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 137998641856532) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205973) (lf 1153055654555844622) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159251) (lf 963869282075574307) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 8855256905078282829868) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 16845946950) (lf 14967038111) (lf 14967038111)) (node (lf 141303889133792) (lf 130851950936086) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 125905692598437) (lf 15033983072) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 9150485879449511854132) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1130538760359821392) (lf 7047274535) (lf 7047274535)) (node (lf 3457321) (lf 9002902910864219226148) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 140748494929956) (lf 155653)) (node (lf 6641602578041397330052) (lf 6198817656675055681552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 116560312827956) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 138004547862616) (lf 7986798631) (lf 7986798631))) (node (node (lf 13356032135) (lf 3490145) (lf 13959364688) (lf 13356032135)) (node (lf 59926403915789) (lf 6420223629252828135454) (lf 59926403915789) (lf 59926403915789)) (node (lf 130855843971214) (lf 9150666041026793046100) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175177901) (lf 6051198665889813790732) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 1153049061109858372) (lf 11745239183)) (node (lf 134702322458773) (lf 7822203205952626606120) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 1130533258775068692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498612) (lf 9002686729286012026900) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159239) (lf 1116999922052169780) (lf 12282159239) (lf 12282159239)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 15570526312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157561459784024256) (lf 82469278122006) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1204363) (lf 3391803) (lf 936839987327336486) (lf 1204363)) (node (lf 127005875314855) (lf 9150341744470226436112) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 8855337975369133785142) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 78074452492296) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9731907717) (lf 3244397) (lf 135255500439656) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 7084333437505344225310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948553) (lf 747682759421771784) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 130851279847436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851336) (lf 10940039198) (lf 1098992666073038928) (lf 1225023080250851336)) (node (lf 11437233557518980268054) (lf 9150404808059149271080) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 53332287348809) (lf 137998776336406) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775440055) (lf 107762072190996) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302683) (lf 12214362166) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 117659287601196) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 114359611818040) (lf 843843) (lf 843843)) (node (lf 3383707) (lf 1098960780235833366) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 1062940778773020710) (lf 4630814725)) (node (lf 31338833158153) (lf 9150395787665754980368) (lf 31338833158153) (lf 31338833158153)) (node (lf 936859236700815496) (lf 7896107289032050409536) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108608430249) (lf 114358336749576) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1155085) (lf 3449251) (lf 936857579513495608) (lf 1155085)) (node (lf 855780147877691534) (lf 7379562407478526738462) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 1130533257969762312) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314385) (lf 8560027918612425900046) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 9150539916047970631720) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 1130538757407031332) (lf 1827037) (lf 1827037)) (node (lf 66528440164409) (lf 1098959680724205588) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 8191210140077751713934) (lf 1080973874818842696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1044942876092203076) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 108862657576996) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 2097208) (lf 4764803079)) (node (lf 1400875) (lf 8855337954478412857360) (lf 1400875) (lf 1400875)) (node (lf 120960239304844) (lf 7896161336625625464904) (lf 120960239304844) (lf 120960239304844)) (node (lf 9150666052578913616040) (lf 1153029265873731592) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 17043571204103) (lf 756694357259911184) (lf 140753058463800) (lf 17043571204103)) (node (lf 16308920467) (lf 117658348077086) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 137998239203342) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306159669) (lf 9530179598) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 117110136283269) (lf 864786796906020910) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 1810645) (lf 1130533259983028262) (lf 1810645) (lf 1810645)) (node (lf 2056435) (lf 7674593214670058078230) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 100067638165556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 140748494667812) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 11140530214) (lf 548871)) (node (lf 8412526040113556504708) (lf 7379409277394614468624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 123157382692916) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 17181139032) (lf 15638257863) (lf 15638257863))) (node (node (lf 40133315338247) (lf 3195235) (lf 134154378182736) (lf 40133315338247)) (node (lf 11068532865973856059404) (lf 8264898036627138740254) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192777) (lf 123159664394326) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211051) (lf 90169349013516) (lf 7584211051) (lf 7584211051))) (node (node (lf 96217938911367) (lf 9664225296) (lf 8781587036667273412678) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 6715425583125804515368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068487) (lf 747682760361295894) (lf 135804653068487) (lf 135804653068487)) (node (lf 1117027413064843444) (lf 7231862348601457147924) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 118208171532435) (lf 864791194952532022) (lf 118208171532435) (lf 118208171532435)) (node (lf 499757) (lf 7822320301741961707564) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 15973179502) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3219847) (lf 891795195497594902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3375425) (lf 140748628885542) (lf 1597587)) (node (lf 6715398561535624495238) (lf 7084324422609508073488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745161) (lf 9150539923744552026166) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 6124994647185017716744) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11342585993) (lf 3342703) (lf 17181802604) (lf 11342585993)) (node (lf 61026049810447) (lf 95668115193886) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948497) (lf 85221278416904) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992464) (lf 140746884055052) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956873) (lf 810740302842593320) (lf 9076843033735778336848) (lf 9731956873)) (node (lf 135801968418983) (lf 8265006128515753967656) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769429) (lf 1130538756467507222) (lf 66526963769429) (lf 66526963769429)) (node (lf 1117028513516142806) (lf 127553281785876) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 156136825323532) (lf 954868679756480547) (lf 156136825323532) (lf 156136825323532)) (node (lf 21475369020) (lf 131952938975276) (lf 21475369020) (lf 21475369020)) (node (lf 1925349) (lf 138004279394360) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 9076897045045469675542) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 9076843010646034153510) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 7822239221555506102288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1044949476249731208) (lf 7896161332227578953792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899593) (lf 130851011411976) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3020005381) (lf 3416479) (lf 140750776483896) (lf 3020005381)) (node (lf 1071961176664227982) (lf 9150449838557864919070) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 140747891343368) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 747675607227482126) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3556941843) (lf 864785697394393132) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023605) (lf 117659019165736) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827027) (lf 16845684774) (lf 1827027) (lf 1827027)) (node (lf 66527500640313) (lf 90170020102166) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15101075615) (lf 13423370312) (lf 15101075615) (lf 15101075615)) (node (lf 11953940559313576148996) (lf 8265096203806836424750) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 1130537660042870852) (lf 7852597349) (lf 7852597349)) (node (lf 3277079) (lf 129753378816036) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3277145) (lf 127556503011396) (lf 2617434119)) (node (lf 3154468875) (lf 8855391997673941401616) (lf 3154468875) (lf 3154468875)) (node (lf 14966988999) (lf 9150548940839411433544) (lf 14966988999) (lf 14966988999)) (node (lf 16040960235) (lf 1153030365385375752) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 819744752043212816) (lf 1108019656671526968) (lf 81604190059559036492267526)) (node (lf 29140480991253) (lf 131951999451166) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 1130485979774369812) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724918087124272316468) (lf 135249460641806) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 47830836371475) (lf 11678277678) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 8264952087519248678956) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 140748629696550) (lf 6510338079) (lf 6510338079)) (node (lf 25636552798) (lf 10066788374) (lf 25636552798) (lf 25636552798))) (node (node (lf 24741763391493) (lf 14362001443) (lf 24741763391493) (lf 24741763391493)) (node (lf 12027736542807803314182) (lf 8265006135112823734324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 114359611883600) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 8781532974780047196196) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 11140792358) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 86871082516496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745223) (lf 7379562420672666271798) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1130537662727225452) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 15838576728) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 6420241643651337650206) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271053890756680) (lf 9150666047623862812768) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192090799) (lf 8560027917512914272268) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6420178585566483398790) (lf 810737553727979550) (lf 1098987168514900038) (lf 6420178585566483398790)) (node (lf 31339772796967) (lf 7896017203845363302440) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 85222217941014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896983) (lf 9076536755975767752724) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782210711) (lf 963877534855512118) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565801316524) (lf 109962706092076) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305041) (lf 16510050422) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 9002902903167637831702) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 891803991590617126) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 6715398548333900709904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 9150548930943806783542) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 90169080578056) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454313395251101828) (lf 3195253) (lf 135256305746036) (lf 7379454313395251101828)) (node (lf 1360147563759878158) (lf 7896017198347805163550) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16175079633) (lf 891797947497889800) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 6124994650483552600078) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940553) (lf 900812295390167080) (lf 1099005860212703320) (lf 14026940553)) (node (lf 855784546461073558) (lf 7822320299542938452008) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438565960) (lf 1130494776941264932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1117028512710705334) (lf 891794094777892884) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302559) (lf 1116998271643877440) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 7896026214343152943150) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 138005219033144) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 13288128568) (lf 11074183301)) (node (lf 128104447402121) (lf 100065222246416) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027366541) (lf 116561118134336) (lf 14027366541) (lf 14027366541)) (node (lf 136905372803241) (lf 882780298319167496) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11610988683) (lf 3441023) (lf 1107999865461932088) (lf 11610988683)) (node (lf 3557187603) (lf 9150485867354883948574) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610181) (lf 85221546852364) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 8560036925811680657422) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 5704687637) (lf 5704687637)) (node (lf 94300641436780481776877608) (lf 131952670539816) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728667) (lf 1130511269750145062) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 738672808166719510) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 123158188507280) (lf 1008922877850550356) (lf 123158188507280) (lf 123158188507280)) (node (lf 15369576645) (lf 117659421818926) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 936857584546742342) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 17181212708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 114362497499206) (lf 10134560903)) (node (lf 11611234443) (lf 117657408552976) (lf 11611234443) (lf 11611234443)) (node (lf 14966988943) (lf 123158724870216) (lf 14966988943) (lf 14966988943)) (node (lf 1941613) (lf 1044909887320686600) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879765196806) (lf 900799095143424016) (lf 891820484265033796) (lf 9961448981879765196806)) (node (lf 64324987297813) (lf 7379472340983537303592) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 10403086356) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 140747018272782) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256777044238822162438) (lf 864790095440904244) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466523) (lf 7084369473998944649260) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 13154607172) (lf 15101321431) (lf 15101321431)) (node (lf 141303956250817) (lf 10067050518) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 88255274414894044026257412) (lf 15033172003) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 7822320306140008218676) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 1098992668690514000) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 891802892078989348) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3227961) (lf 134151559610406) (lf 1138823)) (node (lf 100617059377319) (lf 7084306408210998558736) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 9150449851752004452406) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 140753864188020) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205152083120300036) (lf 3309929) (lf 2097240) (lf 9740205152083120300036)) (node (lf 846771849111306380) (lf 7895981169550786134046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843409) (lf 1130480481410842632) (lf 1843409) (lf 1843409)) (node (lf 16040943791) (lf 107761535320076) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 963877533244899358) (lf 1153049061244076102) (lf 44531361898505)) (node (lf 30239992635415) (lf 7084369471799921393704) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 891797948437413910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 747678907909849108) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10134659209) (lf 1116992771199516707) (lf 10134659209) (lf 10134659209)) (node (lf 12819292335) (lf 9150539918246993887276) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 107762541953080) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 9076734915458884042774) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 8560226090190170095654) (lf 2483134469)) (node (lf 57727112241189) (lf 95667175669776) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 9150666024534118629430) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 1153012773199069192) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3277175) (lf 936856480001851448) (lf 9597722763)) (node (lf 131403384971407) (lf 7379517371482252951582) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 85221278679048) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 738668407972724750) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 963862690173468712) (lf 1108019656671527000) (lf 10134659219)) (node (lf 1107989974220062870) (lf 9150485872852442087464) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691900407449987481672) (lf 891802896575283236) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528440393817) (lf 8560181044298291658772) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1288081172555022350) (lf 13087801408) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 936856485035114564) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 9076545771971115532324) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3293521) (lf 15838576696) (lf 1105927)) (node (lf 1044928033423917192) (lf 105562780467216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906611397) (lf 123158187999296) (lf 15906611397) (lf 15906611397)) (node (lf 9150666052579048063144) (lf 7305793433487435923464) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11610988677) (lf 94568939282476) (lf 135247849783352) (lf 11610988677)) (node (lf 12148170899) (lf 9150539910550412492830) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1130494775464869902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 9529917454) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 11544059948) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 7822203208151649861676) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1130517866820010022) (lf 794717) (lf 794717)) (node (lf 140754200477940) (lf 9076536757075279380502) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 352291) (lf 14227767331) (lf 352291) (lf 352291)) (node (lf 125907571875973) (lf 136351119769646) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 1044943975603830854) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 1044925280483213348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 130855172161606) (lf 11208351879)) (node (lf 15771984011) (lf 9150666003643397701648) (lf 15771984011) (lf 15771984011)) (node (lf 16040648847) (lf 9150548947436481200212) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873069) (lf 1153049057083326472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365063) (lf 954870333050617872) (lf 8560226106682844512324) (lf 87420906365063)) (node (lf 99517816152213) (lf 9150359772062875484200) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 1130511268542185492) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641205941) (lf 6051207677487115059220) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642899) (lf 963869287243235380) (lf 14429642899) (lf 14429642899)) (node (lf 2056347) (lf 100067101294636) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 13959913552) (lf 1826975) (lf 1826975)) (node (lf 141303889133760) (lf 134150485868566) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 99517145063557) (lf 16107724912) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 109963242962996) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 140751448268880) (lf 7986864231) (lf 7986864231)) (node (lf 3309867) (lf 1044925280483475492) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 9003056033251550101540) (lf 90119)) (node (lf 8412526040113757855906) (lf 6420178585559972954128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 8855401024664405458996) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 138004682096728) (lf 6912794663) (lf 6912794663))) (node (node (lf 7305658333200028598407) (lf 3514795) (lf 127557308317776) (lf 7305658333200028598407)) (node (lf 11068316684945203691532) (lf 6715371534432717832222) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130856783577230) (lf 131955623329876) (lf 130856783577230) (lf 130856783577230)) (node (lf 15906676909) (lf 6051207673089068548108) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911371) (lf 1116982327450206224) (lf 1153055658179723332) (lf 96217938911371)) (node (lf 846776247694688404) (lf 8264925063722461151272) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116164807) (lf 1130537656821645332) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027414004367540) (lf 6125057704176870785044) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14429642887) (lf 12080930868) (lf 14429642887) (lf 14429642887)) (node (lf 532541) (lf 8855301941074556616748) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 16846225512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 1044917583901818902) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3506491) (lf 91265371144230) (lf 1335435)) (node (lf 100617059360903) (lf 92368640737296) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 9150485880549023481910) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642313) (lf 8559928836122088685576) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92918464454789) (lf 3162479) (lf 17181769832) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 7822203200455068467230) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399313) (lf 1130494775062216712) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946257) (lf 134149814779916) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250834952) (lf 10603749406) (lf 1107999865461997648) (lf 1225023080250834952)) (node (lf 11437512781245968695334) (lf 100066832859176) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526963769431) (lf 1130531059885998102) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775308983) (lf 108861583835156) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269907) (lf 13087719478) (lf 1269907) (lf 1269907)) (node (lf 175926223011896) (lf 9150593961442522431532) (lf 175926223011896) (lf 175926223011896)) (node (lf 942187) (lf 10402594872) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 140747555405846) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 140748629147686) (lf 9463472261)) (node (lf 57728185999397) (lf 98965710602256) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 8855337980866691924032) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 9127526408) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140957195) (lf 3539321) (lf 108857557303352) (lf 1140957195)) (node (lf 1071961176664260774) (lf 7822284265248361283614) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 9002749776382260445198) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161436819) (lf 878297596391964716) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 116559507521576) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 140748495478820) (lf 1810643) (lf 1810643)) (node (lf 66528306077785) (lf 9003056024455457079316) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1302673) (lf 13422362659) (lf 1302673) (lf 1302673)) (node (lf 1613893) (lf 8855337970971087274030) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1130531062973005892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 114360215797796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 108864805060676) (lf 1543626759)) (node (lf 3154485291) (lf 9150485859658302554128) (lf 3154485291) (lf 3154485291)) (node (lf 129756332327052) (lf 8855392028460266979400) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449976939) (lf 7674737322161552801800) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 878294295977984016) (lf 1099008059235991608) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 9150593953745941037086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1130512367651176462) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306044981) (lf 127552879132686) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954862087049461892) (lf 900815593925050414) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 7379508371979579588652) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 747680007421476886) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1080981571400237142) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 7379562419573154644020) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 7305793448880598712356) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 107763280150566) (lf 155659)) (node (lf 1368103) (lf 7822131135164449013776) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 9150666023434607001652) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 17181925464) (lf 15638257831) (lf 15638257831))) (node (node (lf 22541129293829) (lf 3260771) (lf 135253889826896) (lf 22541129293829)) (node (lf 11068532865973856010252) (lf 8855193846986918133790) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750363153) (lf 9150666042126304673878) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584210991) (lf 738667308461096972) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671480967) (lf 13087408144) (lf 9076734941847163109446) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 7084360464600666636328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 1130494776001740822) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 7305649324896429572116) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 900819991971561526) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 8265042159511796252716) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 16846274670) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227907) (lf 8560181045397803286550) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7674728331454972461094) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 7822194185559232315408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455614661) (lf 116560447045686) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820872) (lf 7305586267904576503816) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13490069641) (lf 3375473) (lf 134156391448686) (lf 13490069641)) (node (lf 61026049777679) (lf 7084360459103108497438) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 137997836550152) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792662171752) (lf 6051198666989325418510) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 114908697059465) (lf 819747502097350696) (lf 1153049061915164752) (lf 114908697059465)) (node (lf 105015642742935) (lf 8855301938875533361192) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 140747891458070) (lf 66526426865737) (lf 66526426865737)) (node (lf 1117028513516142774) (lf 134150351650836) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 156136825651220) (lf 954868679756505152) (lf 156136825651220) (lf 156136825651220)) (node (lf 21475369016) (lf 136350985551916) (lf 21475369016) (lf 21475369016)) (node (lf 1990885) (lf 138004547862584) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 91270471270436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 1153049059096592422) (lf 10000375941)) (node (lf 10920940896786378440740) (lf 7896026197850478526480) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1486246156182241290) (lf 8265096213702441074752) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 136904835899561) (lf 134149546344456) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 114355115524152) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 105563719991326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 140754333794312) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731804368) (lf 7231871352502177021966) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5704425491) (lf 864785690951942188) (lf 5704425491) (lf 5704425491)) (node (lf 66524279119913) (lf 8855446054063609479208) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056415) (lf 91269867438118) (lf 2056415) (lf 2056415)) (node (lf 13872496543862660726840) (lf 738672806019235862) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1581201) (lf 963886879429279828) (lf 1581201) (lf 1581201)) (node (lf 97926681115941660810297348) (lf 8855392014166615818286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1130538759554515012) (lf 7047258181) (lf 7047258181)) (node (lf 3326231) (lf 130852890460196) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3293529) (lf 129755526299716) (lf 4764917767)) (node (lf 7181033515) (lf 9150539902853831098384) (lf 7181033515) (lf 7181033515)) (node (lf 16040730823) (lf 117661166649416) (lf 16040730823) (lf 16040730823)) (node (lf 15906726059) (lf 936823495189987336) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961376916589078724614) (lf 878301992559493136) (lf 140753863868472) (lf 9961376916589078724614)) (node (lf 31339638464533) (lf 136350046027806) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 1130493676355878932) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724918087124272185396) (lf 17181032462) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 47832447049751) (lf 13087653934) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 8855247897879028072492) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 140754334040102) (lf 778327) (lf 778327)) (node (lf 25636487262) (lf 107762206408726) (lf 25636487262) (lf 25636487262))) (node (node (lf 88253503491431971867082756) (lf 14362632278) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 8855301945472603127860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 138002668650576) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 9002893903664964468772) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 127554489745446) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 6420223621556246741008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 7822284278442500816950) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 140754334613612) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 15972810840) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 7084324430306089467934) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791027728) (lf 131956428636256) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175194343) (lf 9076536751577721241612) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 864780749256523806) (lf 140750776631366) (lf 1187857)) (node (lf 31339772698647) (lf 8264952085320225423400) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 137998776074262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 91269397528596) (lf 7986896951) (lf 7986896951))) (node (node (lf 118209782145159) (lf 1008906383028650038) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 7896161321232462676012) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 16846340214) (lf 17248821469) (lf 17248821469)) (node (lf 3318163) (lf 9076689879462610255894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 8560181054193896308774) (lf 2483101701)) (node (lf 1384489) (lf 7379481334988652527632) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 117659958689846) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487591464) (lf 1153011673687425032) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1138699) (lf 3277173) (lf 17181868148) (lf 1138699)) (node (lf 1360147563759845390) (lf 8855247890182446678046) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16174948497) (lf 1130512367248523272) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363565) (lf 82472901722126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 936828446616682632) (lf 900827139132686376) (lf 1108013059601662040) (lf 936828446616682632)) (node (lf 1107989974220161190) (lf 7896107275837910876200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691900407449987498068) (lf 11007123492) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1112522164304265398) (lf 81369766494228) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 157232243326990) (lf 12885426211) (lf 157232243326990) (lf 157232243326990)) (node (lf 1597507) (lf 9150404811357684154414) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 17181925432) (lf 1990887) (lf 1990887)) (node (lf 3211535) (lf 747687704002871332) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13959299128) (lf 13221666949)) (node (lf 128104447385737) (lf 7379562399781945344016) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906611409) (lf 8855401031261475225664) (lf 15906611409) (lf 15906611409)) (node (lf 132506789159081) (lf 74772696727560) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95117487743109) (lf 3473791) (lf 140751447654456) (lf 95117487743109)) (node (lf 7717953587) (lf 109961766567966) (lf 7717953587) (lf 7717953587)) (node (lf 48933972254741) (lf 85221547114508) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 8707610878401625505806) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 1116987276527599660) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511308765289750364200) (lf 136350717116456) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1126021967398977690) (lf 891803996086911014) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 141303956300009) (lf 8560027923010472411158) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1335331) (lf 1080980466318344227) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 9150593962542034059310) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 1130517868967493702) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 882795691481956388) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 13288276038) (lf 11208302727)) (node (lf 15772000427) (lf 8855446040869469945872) (lf 15772000427) (lf 15772000427)) (node (lf 16040730767) (lf 9150666034429723279432) (lf 16040730767) (lf 16040730767)) (node (lf 13429734148749317144620) (lf 1098953083654438920) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87420906365067) (lf 900809545336029200) (lf 8560181070686570725444) (lf 87420906365067)) (node (lf 93089501971846011145191444) (lf 7822194198753371848744) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 52232775720983) (lf 16845537300) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641320629) (lf 1044913185855569934) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10256777044239291965446) (lf 900818886352863267) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056371) (lf 7379517379178834346028) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 16845930564) (lf 1843423) (lf 1843423)) (node (lf 141303956119745) (lf 127553416003606) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 99517413531813) (lf 15033720928) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 7896107282434980642868) (lf 13490512007) (lf 13490512007)) (node (lf 7986815079) (lf 1130537660848177232) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 8560181053094384680996) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 135251071254566) (lf 1204359)) (node (lf 96218610196615) (lf 7379454313390888255504) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 105565330604086) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 140754334679156) (lf 1908841) (lf 1908841))) (node (node (lf 9731907719) (lf 3342697) (lf 129757942218856) (lf 9731907719)) (node (lf 1062952877763674276) (lf 8855211861385427648542) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1974481) (lf 1130484879457419272) (lf 1974481) (lf 1974481)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 1080971123556745246) (lf 9076897071433748742214) (lf 44531361882121)) (node (lf 65424633258023) (lf 7379517376979811090472) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 1130512368188047382) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775538391) (lf 8560036929110215540756) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1237129) (lf 1116992774085738550) (lf 1237129) (lf 1237129)) (node (lf 12819292319) (lf 116559775957036) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 138001863180344) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 1153035863883120662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 9002947947960004640806) (lf 4630618117)) (node (lf 31338833174537) (lf 7084360451406527102992) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 131953610063926) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 9127264264) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3309943) (lf 107758045659192) (lf 11476770955)) (node (lf 105015105872015) (lf 7896026205547059920926) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 137997836812296) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 7231862345302922264590) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 963877533915988008) (lf 140753863868504) (lf 12013707411)) (node (lf 35737953558581) (lf 109962437656616) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1130512369127571492) (lf 778333) (lf 778333)) (node (lf 66528440393785) (lf 9002902902068126203924) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671546511) (lf 954873085252239432) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1130517868833275972) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 1153012775078117412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3342673) (lf 15972810808) (lf 1006706695)) (node (lf 1044928033423917192) (lf 7822320286348798918672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832672909) (lf 9150666030031676768320) (lf 14832672909) (lf 14832672909)) (node (lf 8855486620552901755048) (lf 7674728314962298044424) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774698310208405636) (lf 117660831105059) (lf 17180590136) (lf 774698310208405636)) (node (lf 16308936883) (lf 116558836432926) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 10403037198) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 107761669537806) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925125) (lf 11543273516) (lf 12147925125) (lf 12147925125)) (node (lf 172627352502314) (lf 7895990184446622285868) (lf 172627352502314) (lf 172627352502314)) (node (lf 761941) (lf 91269867700262) (lf 761941) (lf 761941)) (node (lf 136905708437736) (lf 91269531746326) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 417827) (lf 14228414548) (lf 417827) (lf 417827)) (node (lf 15369674949) (lf 7379517383576880857140) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 1062939679261130788) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 134153707094086) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 131951059927056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845455) (lf 117661971955796) (lf 16040845455) (lf 16040845455)) (node (lf 15906726061) (lf 1153055654153191432) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387271) (lf 963859940119330832) (lf 1153035866970128452) (lf 96216999387271)) (node (lf 134702322573477) (lf 94569274638376) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 1130512368053829652) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 6124994653782087483412) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671546503) (lf 1008905283517022260) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150015983770) (lf 7379562415175108132908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 16846028880) (lf 1843297) (lf 1843297)) (node (lf 141303889002688) (lf 135249997512726) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 125906229469349) (lf 16644333688) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430036103) (lf 8265096207105371308084) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 140754334384208) (lf 7449927751) (lf 7449927751)) (node (lf 3375405) (lf 1071946878650351652) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 9076843009546522525732) (lf 155655)) (node (lf 8412490009117514285188) (lf 6641539514444890226704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964805) (lf 117659824472116) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 138005084799064) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122313) (lf 3539297) (lf 129756331606096) (lf 1122313)) (node (lf 11068532865973856059428) (lf 7379454321087469649950) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130856783495310) (lf 136353669906516) (lf 130856783495310) (lf 130856783495310)) (node (lf 1080994218402152620) (lf 82472767504396) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671480971) (lf 9663963152) (lf 936857580050448454) (lf 10671480971)) (node (lf 1098981675319574692) (lf 9150368779262130241576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 118211661586583) (lf 1130538756333289492) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150688575524852891828) (lf 90169885884436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429905047) (lf 12080144436) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 9150449846254446313516) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 15838961772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 1153029266813255702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3522875) (lf 1044926379994841126) (lf 1597579)) (node (lf 127005875364007) (lf 6420241635954756255760) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 109963377180726) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642281) (lf 81372987424776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11342520453) (lf 3211631) (lf 130857722298476) (lf 11342520453)) (node (lf 1433647) (lf 7895990176750040891422) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 10402988040) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 135249326424076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79724190736521) (lf 13087522846) (lf 140751447720016) (lf 79724190736521)) (node (lf 11437512781245968695318) (lf 7822284270745919422504) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526426882121) (lf 1130537656955863062) (lf 66526426882121) (lf 66526426882121)) (node (lf 135805995245751) (lf 114359142055956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 900825483422752832) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 123156845821996) (lf 175926223011896) (lf 175926223011896)) (node (lf 106994141370981130044981282) (lf 16845045816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 9003056025554968707094) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 8781695105466144456742) (lf 10000343173)) (node (lf 57727112224777) (lf 7084369458605781860368) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044945627757707400) (lf 9150485886046581620800) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 127552476479496) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3020005387) (lf 3187075) (lf 1044943972181000248) (lf 3020005387)) (node (lf 1071952929991475342) (lf 7896071241543333707806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 1130537656016338952) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 9076536752677232869390) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 8855401018067335692328) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 140754334023716) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 1153055654958497812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1581215) (lf 13423108168) (lf 1581215) (lf 1581215)) (node (lf 11953940565910847266882) (lf 109962840309806) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 1130533261996294212) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 11006574628) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3178841) (lf 114362363281476) (lf 2617368583)) (node (lf 3020251147) (lf 109960827043856) (lf 3020251147) (lf 3020251147)) (node (lf 129757137731724) (lf 116561655005256) (lf 129757137731724) (lf 129757137731724)) (node (lf 7315742795) (lf 891787498916200456) (lf 7315742795) (lf 7315742795))) (node (node (lf 25840603750411) (lf 774708755769425936) (lf 140753326932024) (lf 25840603750411)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 1130533258372415502) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528305913909) (lf 129751902421006) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 7822230229749414133804) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1107976778201088038) (lf 6510338135) (lf 6510338135)) (node (lf 210014640652382) (lf 8560036930209727168534) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1351717) (lf 1117010366271782998) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 7822284277342989189172) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 140750777180230) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 882795692824231972) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 108862791794726) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 8855148803294062952464) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 131953475846196) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1130533264412213352) (lf 16577847527) (lf 16577847527))) (node (node (lf 40134926016521) (lf 3309923) (lf 17181573200) (lf 40134926016521)) (node (lf 95119232770189) (lf 9150341752166807830558) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 131955757547606) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 7231862344203410636812) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 756694358199435294) (lf 1153035867104346182) (lf 11745222791)) (node (lf 1098981675319459988) (lf 7379508369780556333096) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116066455) (lf 10403102742) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 738671708655091732) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488007) (lf 900827140072210486) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 8855337969871575646252) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 16375832692) (lf 15101321425) (lf 15101321425)) (node (lf 3260675) (lf 8707754997987748134934) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1153029267886997542) (lf 1089541)) (node (lf 8486285992611741450374) (lf 9150359758868735950864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 8265105215404137693238) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 675614716802023432) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110512261177481) (lf 3457393) (lf 135255903092846) (lf 110512261177481)) (node (lf 1360112928808026126) (lf 7379508364282998194206) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16174948553) (lf 882790748243132424) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662138960) (lf 81373390077966) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731940489) (lf 864783491727163427) (lf 9076897076931306881104) (lf 9731940489)) (node (lf 135802505322663) (lf 9150449844055423057960) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 140754333909014) (lf 66526963769417) (lf 66526963769417)) (node (lf 1117028513516011702) (lf 135249863294996) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 156136825651212) (lf 963875879145463872) (lf 156136825651212) (lf 156136825651212)) (node (lf 17248559295) (lf 98967723868206) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 138005084799032) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 747687701855387684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1153055656166457382) (lf 11074117765)) (node (lf 92919941079177) (lf 8855256889685120040976) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832771269) (lf 8855392024062220468288) (lf 14832771269) (lf 14832771269)) (node (lf 128108474212521) (lf 135249057988616) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743115) (lf 3383707) (lf 1044949469739221048) (lf 95117487743115)) (node (lf 1466419) (lf 7896107270340352737310) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 10403020812) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011597586640) (lf 7674593210272011567118) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3556941829) (lf 900814494413422636) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023593) (lf 9150593959243499175976) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 137999849816102) (lf 1826971) (lf 1826971)) (node (lf 13872496542763149099064) (lf 7231862349700968775702) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1843345) (lf 963886881576763476) (lf 1843345) (lf 1843345)) (node (lf 11953940565910645915652) (lf 116559910174766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 140750642962500) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 134151425392676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 134153572876356) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 116557896908816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027382927) (lf 8855446071655795523656) (lf 14027382927) (lf 14027382927)) (node (lf 16040943787) (lf 8560226073697495678984) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448974183116652550) (lf 864780748316999696) (lf 140753998102584) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 6641602578033813061672) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 747682760227078164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434528969722038816768052) (lf 78071231610894) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10256632915856606773254) (lf 819754099167117364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056383) (lf 9150395803058917769260) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 1269816) (lf 6376054815) (lf 6376054815)) (node (lf 210014640652382) (lf 108861718052886) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88255274378863047984037892) (lf 14362001475) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 9150449850652492824628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 1044949473161969744) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 9076680879959936892964) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 129753513033766) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 6641584550441164013584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1130537662861443182) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205152082650513412) (lf 3228009) (lf 16375513176) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 7379472335485979164702) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271052884049936) (lf 136354475212896) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507192058031) (lf 91268860657676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9346855575561) (lf 864777994370547742) (lf 9003056051943247773766) (lf 9346855575561)) (node (lf 65424767508519) (lf 9150395800859894513704) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 882790749182656534) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798647) (lf 7305658332095684329492) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551422750854) (lf 1080963977066709046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 2097307) (lf 17248821457) (lf 17248821457)) (node (lf 3326211) (lf 936831191771381782) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1153030367398641702) (lf 4630585349)) (node (lf 31338833174565) (lf 7822203192758487072784) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 9150593966940080570422) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 91268592222216) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1006739467) (lf 3309941) (lf 17181884534) (lf 1006739467)) (node (lf 96218744414351) (lf 9150395795362336374814) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 936833943771676680) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363561) (lf 6125057700878335901710) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 954855490918711336) (lf 140753058463832) (lf 1204243)) (node (lf 1107989974220161174) (lf 8265042157312772997160) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900403601495457864) (lf 16845668388) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2039929) (lf 1044916484390191124) (lf 2039929) (lf 2039929))) (node (node (lf 157236471259158) (lf 12886237248) (lf 157236471259158) (lf 157236471259158)) (node (lf 565315) (lf 100067235512366) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 891820488761327684) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 720952) (lf 13221798021)) (node (lf 92919873962120) (lf 7822284257551779889168) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832771213) (lf 9150548936441364922432) (lf 14832771213) (lf 14832771213)) (node (lf 136904835670185) (lf 1098953083654176776) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9731940485) (lf 3506559) (lf 127550328864824) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 7896161313535881281566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 137998105247756) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 8781397854696597929998) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925139) (lf 1116999921515298860) (lf 12147925139) (lf 12147925139)) (node (lf 11511308769138242404392) (lf 7084333445201925619756) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810525) (lf 1130512369261789222) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 8707601875600417259542) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 303139) (lf 1080980471888609364) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 123156980039726) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 108862053744710) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 891802890870915108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 127556637229126) (lf 13355786375)) (node (lf 11745452171) (lf 9150593946049359642640) (lf 11745452171) (lf 11745452171)) (node (lf 16040845511) (lf 131954818023496) (lf 16040845511) (lf 16040845511)) (node (lf 1639370194860933164) (lf 1107960283043397640) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 96216999387275) (lf 900799095143686160) (lf 1153030369411907652) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 7895981175048344272936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 85222083723284) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 140747018534926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546515) (lf 900818892459933748) (lf 10671546515) (lf 10671546515)) (node (lf 1400987) (lf 7822239236948668891180) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 13288824902) (lf 1827031) (lf 1827031)) (node (lf 141303419248833) (lf 129752439291926) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 95119098552453) (lf 15033172035) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 8855337974269622157364) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 1107999867945271376) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 8707755005684329529380) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 17181229094) (lf 1335431)) (node (lf 127005338443943) (lf 7822176171160722800656) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745221) (lf 7896107283534492270646) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 140754334695542) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11342520455) (lf 3178861) (lf 130857453863016) (lf 11342520455)) (node (lf 1062944631225090188) (lf 94568603549726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712273) (lf 1130485978969063432) (lf 1712273) (lf 1712273)) (node (lf 1080995317913796782) (lf 9395961868) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1224988445433233416) (lf 1116982328389730334) (lf 1153055658313941062) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 8264961092519480180776) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106603593) (lf 936833944711200790) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775538359) (lf 9002758786880050085908) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1220745) (lf 1116999922186387510) (lf 1220745) (lf 1220745)) (node (lf 12819226783) (lf 8855401020266358947884) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 108862053597240) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 1044917583902081046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 9076734924254977064998) (lf 2483200005)) (node (lf 57728185999399) (lf 7379508356586416799760) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 136351656640566) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 107761266884616) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3342711) (lf 1044942872669356088) (lf 11476787339)) (node (lf 131404458746023) (lf 8264961087021922041886) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309199059) (lf 1044920334828765192) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 7305649321597894688782) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 11275624488) (lf 140753998102616) (lf 14161191059)) (node (lf 31339772813353) (lf 7896161319033439420456) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 137999715860516) (lf 778323) (lf 778323)) (node (lf 66528440295513) (lf 9076734914359372414996) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12819095695) (lf 963880277192015907) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 9150449847353957941294) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 107762542116932) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 11006312484) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 16375513144) (lf 1543577607)) (node (lf 127554691580040) (lf 7896107262643771342864) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906414733) (lf 131954281152576) (lf 15906414733) (lf 15906414733)) (node (lf 9150634525732254580904) (lf 882780299661443080) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 734173610343907344) (lf 1099005860212703288) (lf 1171471)) (node (lf 12282388627) (lf 8855401012569777553438) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 16845488142) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 108861181181966) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 13087637548) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 8264925065921484406828) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 137999850078246) (lf 15101305045) (lf 15101305045)) (node (lf 140754200477928) (lf 747680005273993238) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1351843) (lf 14227767363) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 7896026217641687826484) (lf 14295801989) (lf 14295801989)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 1098968476816965668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 135253218738246) (lf 11208417415)) (node (lf 1417261) (lf 136349106503696) (lf 1417261) (lf 1417261)) (node (lf 130856783577286) (lf 9150593983432754987092) (lf 130856783577286) (lf 130856783577286)) (node (lf 16175177957) (lf 6051171644292049518604) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 1044942872669519940) (lf 9731956871)) (node (lf 103915996881045) (lf 6715398561528040243240) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 137998642118676) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 82473304375316) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 1080962877555081268) (lf 12282224791) (lf 12282224791)) (node (lf 1548349) (lf 7822284272944942678060) (lf 1548349) (lf 1548349)) (node (lf 53332690018385) (lf 1269848) (lf 53332690018385) (lf 53332690018385)) (node (lf 141303352131776) (lf 17181098006) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 99517413499013) (lf 16643981379) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 8855392017465150701620) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 127553751547992) (lf 7449927719) (lf 7449927719)) (node (lf 3391789) (lf 1098968476817227812) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p41428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41d482981991e4a0efc83d8d791aee078402d817b005a015c7e182ed001241dc2ef860d089e155426185c508a219c2004c009000217cc3a585cf20611c567598311023a0224045811500c20174043805b07821c548e18787205a35647678d5b037a044c23c81990026008c78c90232072065c279850f0a0e0fc481f85550e863b4c1f185e90bbe17b43ae825d16751e1e18891c308de3b3466d8cd908d610b41e08ecb1da21e1c20085b50c2a182c76c8743089e15540a184c909ba1d7438c8c6a8e2b3e44759811d00c21c548084ed3899613848ce82f120791c561e080890116018402e805b08de3b347658ed1085a11b42358ed70f0e100430a860b1db23b4c3a1871508a23b523c3ccd919b61e1a885c5630aa93e46759811d0112022c02e808703323e44770831100b6078430c82310782030c15b82c120ce3c9c82a90831afa35ec8859085085e177c12884011f8a11e4279850f0a0e0bb484685550e86467426b908b08b6421c338829f050617145c886f516c94676003800123411f0e46487c2a2170b048448d7b1afa4154188805b03c2186411882a707821874452c74b0be6098402b8479021200b40a1855508b6421c2e486a30cca18cc3478893118e229245bc38d03a51e563ca88b6a18711ac28385549f233acc7c850318c6607c47cac7e911293e4602d8619078201742378edd19be3374444c42d080211ac3c3c507089e155238ac5fb001600242e486650c66224c3c388890e2a169a7c0c87910813ace8e28311023a017c030806300b63acc7c08f8923863d8a7c0c11d0112022c030806300b606647c090312186441c0f082330c26183488591fb22113e0608e808b022a018402e805b23863b3c81c8f19204606f40898023032e13cc28791a70e8640fa759d1c506220224045805f00c2018c02d91ed1d663d840f082330c2e184c3068f951f223e348ce8f809d670c448e291ed00be018402e805b238611bc75951ed8112022c0cc91eca34f13548d351a182aa468429b51fd90d21fa646487e8a33b1d048ce51fb8e9646728f6c06100c6017402d91fb1dbe403c792905320ea11d40f0823309aa41ec30691ed20ed47ee8e1846f1d9147e63698730a3b304f41be51c5a38a0c448ec51f78f321fba8fac1a7018147be08a81d2a3b3047402f806300ba476408e80890116018c02e8199237e47bc0888edf1dd23aba8dfc06100c6017402d800b000e0004770907320223c9c82a908308f6078430c84d5211208c48f6908504a246fc7e251ef83320224045806100c6017402d800b000e00048f98eaf1dbe403c8298f2520ea11d40f084d520f647b483b860d046209447e191bf8bb20bb48df83cca3db002c00085cd0be61d2c8f74eaf8116018402e805b078211bc7648edb1dc63abc30c84d5080213cc28791ed1dd547ce08a84a103a53ba6005800108de11b42198edb1dc63abc7728ee90e9613542e685f323dd47c62e691ef8c66466c1e651ed8e86469a8f5c89923d322a443551e785e230028e2c11d0116030c0e380c9238947962b0849b08c54716188805f00c2018c02e808700b607441cb91c5078a47948398f712022118c30c819903c2158c1188f27210613545c5844b0caa195c3bc908ea3cb12645c6855b0ad22e348ee8a96a3c70bf42f586d70e1147161c782710536077c8e28d7d1af63b848398f7120220df408483c10c32050411891d583ee00b28e2c2710536077c8c491d708aa472c76f8d771af20424239837d22f647140a081ff0059472e23791d48fb7472c3ed51e18d120b228efc2511f8947760da87a38fb61e8c8edc87b0b1147667b891d79ede11bc75a51d588da0b228e9c617046147460f08232a39f09c416451cd82220b228e5c8cf10f547260ac815f0059471e2b184e8a38b09c48c4837d08aa155436e814505c9470e0f086190465470641d88c9103112b62b084ad08c546762f9919ca37f05548dec83f0f8b22a43e248a39172228a8ddc6d30e0146e664a8683174d46de8d18532a34346843e151b58016000429d91a3079146ce464883aa36318641184861919e21828d7c7d110f91ffe46587fe90cb221443248638f36218a8d6c00b001200042ec83cb03e246ae42088790fd946a61c79188a34f002c00083c9234b14dc8d1c83b23432324434519f901a230c3e9519d801600042e683cb0c66466e41d88c91129466626e84c8a32f19ac343519584e20b128c9c6090cb14646138868503f20a728c7c5dd0e0616d432c46638b521cb2330c6610b52198a8c6c60f0e5922be0b183df09e11e763ce88aea317078c0f2837ca31309c4150518786c60b128c2c79d0f7e04828c1c82d0fa3232c3e8518188b20a728bfc1f507220a6a8bec3831725202e465880aa2f70f0c2aa517991f223d401651778976140a8bac2d922e709c41c8837ca2e30b44193516f8bd20f8a8b6c8c70fe145ae8a683aca2d3236441ac3a70f431e8441a51678f0e22242d351658eda458e46a880591622012401c8cf1005458609d802ca2bf12f4275515d83f609728adc3ab22b306e48abc82b22ab233c3ed515391ae1f8e44287e2919b233c466515187220a728a7c3ab229b2334467882aa2970e141d580c9229320cc0d7879f8f3e1f5a8a3c0c9035e04848a2c7d111961ef28a1c55b070a06b22c6c56b036d162e2c6853d0b15) (q (ReplayFast.packedGroup 6 0x213c1f543e987720fa28fdc57503a514661e0843123f5145e28b854b0a31499e25e85148183040c016827701a20302932c6d30bd21712931c4d50799498692c8172a2df0efc8b7525f806e025a92ec32124a12276414889d0c5d496e1dc83ed02e249663e5884aa4af180427f83eca4ab48ec031889b012e1eb643c87ac8677185403b840086730ce41b4833aa34f075c8d352538e020b74382525183b24932927c1d9062e08fc10b920d0c691ede45c87b6a49b17e40358216a497076409c8315042e05cc3f9c7f30f9722a43e5430f83f6058c185c30f06c20c2a924c569248f1dac922d153036d490e2bb83f10a2146c604191b0a48306042bc8514a47f10e42ef86589d472fc41c0838316e1080e0ef804f04053a862b590308e173a8474e86a71d451c1638585ad0e0920064588800a47b1b9c629523b8bee18ca91cc5ed041548de26f8554a46b02ec06e4233873a0e7c119523385de4662917c39b066544a62e1802ca1a343449179129224148c62d485ab8b561a7a917d0d1219d44a63a49128a2cb459415951238bca465a422c8c7108a0faa0f7c1d700760a0c0f750d1a1a2448c3a390cca1a31d2c3a290d0a1131b4c8c647338176044a397c72f0b6a1cca843d08721121a8c842522d83c248ae30b8232a4530e5c8e7482791b20d7441b8826864f0c9c46988139186204a913c72d0e560cc42894edf897e1b7a459c8c911653b4e7698edea44b078c139802ca413018c9045223862e085a910c01f0b8943ae30283eb87720faa86dd0eb0e8e1d1486d50eba1d61d2c89d521f8fd622d645488b4a43b0b641be521b8e7a1cec86b521983c2184c2e25217a2da1e9290ac5750901484e03890a2a42329143738a6ea41f23243d3520da2da224a42dc87910b5482e8e08854a4130ee41f59207812a48164229203918e1e92900c271058547fe6d782ed1a0947ee02583e2a3f317143b186d90aa947c6303865aa3db0d7441588cf1041477e43e858691830e141d4479b8f3623028ebc3b7079547161dc83e6a383231c42247ef8a92118a3ccc7ef236a1e6442151bf83ae07ba8d6c763235946d61db85cd08360f2a8d6c6d50aa9469e17685cf007e07c28d0c5cd083e18ca8ccc1d900d60c5410a87f186aa1fc44638816a14709c405f8112a07b06042bc81c2a0633bd42c3502d8ac60f442314f918ca212bc3674f198b123bd61d5886391062214419478b8ab214a42c145038a06218c3ef4789801e1e2c3c44ef18b123bbe3b68ee9919a21ea3c3c50f0f0d3b7e84890590e86428a769ced320ae1d0484c4ed38e961cfc8304ecf8bc2094432e44738b9e07ba004c009023a017c2398f709d670cdc28a82d9097a0592239ceb300130474031800920e60024030806308e6403a270c4dd09c21552766c57d03a511ce004806300ba11cc76f4787866247e2239c063001235e46bb878700b604540de8edd08e60cb41948ecd06f911ce2398d791aee016c08a81bd1dba065c01181410286044c15e8ece9d9b04547668ed303a51e1e3c3873703c20024044808b00c6016c0cc81871e4a414c83a874b0e9241dc840907d0c1a1b0c2ee82310cb2094421c8fc320ca0bb48d64edd817e0adc0894ed38b2e42023c3c4f300120224045811500c606640c38f2520ea469c8328ed305820adc23981090f0d3b662ee865a8017002c00091f0914b0b841be48898ac6119a40ec6fd0eb91f0e1e084330c1610023c8c2d906690026004811d00c20174764846f20211c563f488188013222430c81e10e2a0474044808b00ba3b843e19067114a0cc41968329211a41546bd8d7d0782016c0cc818702f23c9c84184010e8611ec23c842f211242142fd80091f8a17b402b8ed5017e0df476c86a10d9218d414b889904161e44173881d06a93b666bd8d7d211e0ec43bf877b0b2a1d742aa86d523312296444811d0f86419c02e8ee10c3207841e087150112022c043805b238608c416081991e4e415484188a5085e09442008fc509e6143c176908d0e8630948ce84d7211e1d5c84548a5a106415484482a71af635f41e088a5210921ae3c8886b0a6d1f0e08e88890c32078438a80890116021c02d87c3238608bc198908d20aa0f1430c83c100b606640c38f27210610043a1844b1db2477a3e1c11d00ba222477081bd1af635f430c81e10e2a02240458115010e0adc15e8edd0662086c1949055211a0df41e283c100b606640c38f272106100426a874308963b647e285e10f860b9c102838f03a615f48da47c3800e00043e183549dbb222408e8089011606648df4ed98bb2002c00084d505da0f348e083549d5f3abc77a87411ddd3abe3a1873f1de1222630c83c100ba016c2378cdf19ba3abc4448edc9d5f017404580890c320f0402d8eaf080206647744eaf87e206647574ed79152207238ac11d0e2a017c7b88eb380be018c02e91d68e2b0474031871520e6018403187151d66403a76ac3bf03be015c0164ed1897a1552759c7151d660c4408a806300ba3b4476f8ed383c2016c1198617037a044c23980130046065c28884bd20ca16dc2d4849907c53b4638a806300ba3b4476f400985da0022768c0630e2a35e46bb8eb320ca0b0415e82b7037a0c44044808b022a016c23981090f0e065c0a081431d9f0df42aa859303a63b361d890808f8705543e188188f0f) (ReplayFast.packedGroup 6 0x499430384eb08ce1acc33586590d3e1bcc2e2868703c60a6c1af82c2a5ab4b547e24d3b9a7634f42aa52fd8bb61acc32e52f582323a2a974c42508323fa27fbc45f1fed4b7e2e68630a5b7184420052d59f8e10947e452bba1d649e494352858ec21b4c3af527d8e861d2c80352658a961202913c2592436489a762d2bd0bd23b12913d2271fe6103c7fd525b9f92495e11f8faca4ab184c1174fe59fca3fcc2028fe69fcb10642068fe4a49f150c2405227884a10347fa521b8c3210028b8c60b0801451e3a582a4919f01bc94248cba2f64ba2463c617244d230e036925a917717e492748b9882e4952458c38b228d22be2fc92f49153018496a489180de4aea447c23f24f9223620992da8c070c5c301459f80d6167a442c3bf24c9220e1dc925690f31ce490d447383ae11ca43bc563115d07ce0eb81f283db075c0f641f183ae07c21e3c3b7078d0f261db83c8879f0edc1e74875867a45c210cc1d9043108460ec821087db0ee41f6421583b20852109c1d904250fbe1dc83ee90e7107c97e48378ea24b7a3f2c8370fc91f6641b87d8904722144114829910a220a3cbc8290f2d1ee641487b88f5f20a43d747fb90f21fea3c9c8790f2521b643c886c909b21e442647f991621fe23dfc8b10f7d2036461880c9013232c404478f91961e3a412c8cf1049203e467880e85af22a416b4871915222ea42bc8b910ad1e1646387848b4f22442d34853911e169a428c88d0b4d150643b8540904b21c42a0482390ea1502404c8730a811136429844c8ff72144226435d904a0d723c7c82306b90b5e40482d684df1fec137400f8f1e003a3c6c78d001d1e163c2800e8f271e4c00747978f2e003a94cc5bb0d0d4a1e037928686770f0419d5239882a4a62119c1e104653b7e0ef92388ba71d8c76f41ef8ba607ba875c06f21d540f60d1903ca34f09148d34ecf8c1a3b3a76ec07b1db9051e0d281468dbf1d8c36f427d83c609f2117c1e1045d08b60f0822c8417077c105420983be0822102c1df0409081e0ef82068457078411546718eca19c2200c3c108010b960f282e489930f0c26441c38346070a8e9c07f23a5143e30a850ea387020c8e1526d9f663f942fc82a4a4a30dc41b5833487cf17dc1dc926d07cd2d1e25e851096532d243af8b470ee62ca2906c17700590a9620f9250842f17e40ec920d042d0a7e14f836305494c1634c86c8a607039c0b7524d8d4618b23f9c06b03b24a9c3f9924ca4c7107c9315301876e173420f92b4a5ff15dc24252fd8082498a8bac39b22e91f5e3eb835d110a20923fbc8290fed4ac611f92b0a5f7183c39552f98cd611fa97bc66b0b89494602091a12336498a45fc23f24a11f3638d88bf0f994bd611f8741013648369068632a3a7078419891d2a5e71e2442352f18aee1452960d2c102e54bbe2bd847ea4c70edc2e69262a5db460c1d252eb89f22cd2950c3b925414ba68d6855502861322973c57b03a548de09f855489c7138c91b43cd876e0f32972c1d9042d4ac60ec85f925614b8e188871aa5c3045c04a522b80fe0784198922aa5bf178c8dd52dd8bee0faa96dc5cb0e8a48ea96cc033012d4b5e084802ca54313e41f652038bee49ba3d9d2030f65492e90780969de3142c95048c988f21552287c3c10102143c20048bd80d6492a39ec56309d5003600680ee8c0708f403086030e7a22f2450c5691de10f8e1ca83368463232445040c1877e177c02583e30ac60784129822f046202cc32e80c125ae4b643ad84eb0d7a130423380d100594b663ab86f30b8a1a4c33c86caa5af07842b1871f0b8a04bc33c8466a5ab08f43f8c3170fe2026a969c8c70f652086467882106b94b4632685c4a59f04e4966c4d50082055295cc6d30e554a7695c929ca57713e495d52cb8da24a52964c2f109b2055295dc3b9047a181495d8315250d20ee1db883aa58f01ac301924aa36307848d852c58156292245ec09b0da21c6c45f87f689e31c9419c44ed89da1514278483b89aa010429b886910da232443c883b117a0f342ce871aa55b01bc95652c3827213540b9853725831f34414886ea57f1c9428b40c1877e177c1f1815901814af61df83e2a57749e41f652b981de1edc42452b78c1a094c21e9290a56b010426a8139079a05cc41c87c7918e1f1a959c04d02c9167e2cf859b25630c5410b5295909a4a5438d52af854e1a3a956d28324f2026e0ec809aa55720ec26a88c910d214ea954c6650ce94a9e09c817287970edc1e587a6a54b16dc2dc802ca4f349e442652a388ba1552950c5050aa94a7e2bb8554a53b17f41f5529b919220ec935529980c64a0a197c32b065e0df294bc42f0cb922fe41488be9117232444585a6a52b21e445e484183c208c23cac79510814a4e305842f2523177c32f522383b2018404dc6032445026604c800101354a3e1db803707994a363e887dca51709e41be520fa41e20ea944c03724d54a1e0ec8605042d4a161dc81d90c0a085c1f6831109e61cc2941c3b90c0213dc1f6528180aa068293fc6d10e35227644e87f6a4a30c543a382f10fe2494293ec5f9062a1d2c928920d24e549ee8d98846a4f321e43fa4845908a20e21e5c8c910760f2a93bc60f231a49d62dd869ea4e71724319526da4da18ca938c63324df0fac936d1c1112549ae1db85d509a60f32934c7af1052))) (q (ReplayFast.packedGroup 6 0x3f2210bc06708063f1c7e18431042e23cc7e44f5b80ce07640ce819f1fb23d4c78783150272010410c93030f113d3e7e28f4f0a4a14ac534924f24ca13a2461c6050772019c0ec813900821e2407088c2915f4c3c7ec8ffb1ea622bc7ad4fafa4fa1cdc3a587451fae3f7c30a92b8915f0c544574f5b9fe610c47f34f5189aa14da7a7d0eb241612527a6d1b3008213541e44f138bba18243a9865a9e1747a44254eb1a50613dc7584f098fa2450a763c5c90d5218b2762c385075645343b64eb1909647a429c49bf80d64ac23f9d2ab10e5085e10b8fe9200e3d544df8f1106424b0a10bc5f90fe6173415282171df60c8478947f39e9e3fbc785832109f61fca479c5f91d62224c8b6819f0bf223cc9588f4f054a3bea761c0b101713b062af84e89d7f3ab47e64ebd8d4e3f347e88fcf1d5a3f4a75dc16b0f113ac631986350b9617343538fed1fd63fc4756c6d30ea24bea479cfdb0bf23f647ea8f0911e621cc152861510721cdc3a2916d1fbe4b9436983110e613a568d183c69d23158423048af8b9a22bc80085f9042e4b9439b874722da3ffc44986d325be4bec3538ffc9d1f21c493f4e8982b6051a742c5cb0e8e18ca73fc03d23692f0e5308fbe937f3fec27d9006911f3f1c27d8fd0908b15ec1ce81c281830304077457f85b20c1a05cc9bf0afe02e4022819d108a223c7588ec11d7e13e4036819f025e3ab43c68ebb1d6e0c5430292a724b20fb2447c845137e15fc05c8045033a067c097878d1f863d2c7e3806909f20fa442587cb1f7e3eb47838315254d21164df857f017201140ce8fc5108a01d44478eb11d863b0475f85f709f201b41f6884b238247a44498bc3025e02cc52f8ebb046a12443a58634978714e43a58eba911f211403a89bf0afe02e4022819d1f8a04bc05982351f863d2c7e3806909f2297c1f4884b23823f247df91e911261d2c31a84910a7121164df857f017206740cf812f108a3ac47568ebb1d863adc76093171d7d21167e28483108a3d347eb8f091fb63f647d790eb0c0a13e409c884714be230c8d980e510e62f0c7ea869908be31a43548fdc908b39fc032888f1f663edc7828fb509f217dc09c874b07d2297c42587cb23d24a9c29c8311092231a446180e50d322112447c065062a223c987823f1fea3c4487584f91d07212c3e592a6911f0c5495d8ff51fe63c343a5888f1fee49b273fcf531ea23bec7aa8f490e9608fc2fc90eb054a47047a7889308be49cc7ab4a61862a4aea4dfc077243645c405c8045025e096405948f39faa3c247ed8fd924fa0a92422cbb102da2f0a2c0c6b70cb115fe2bf85808f1b094c03a80b28c6f18243a992b88b034c2c7e2457f817204bc0228fc500ee45c491380b2899b07843098841005a0b7c0a34171a4b63efa060c7b70f1902e605c819d1f8a03040b88ebd1d623b047638ebf09f2067c75684d518c60ede2b1846282e305c496a80b9249e118a0b8cfc5033a02e40608171076e019424192f5099a3fcc7f38ffb1d2200f48da85f71089133606083b700ca067c7e184f914be02ac04e81cf1d06184c420831114c10ede7428f551ea23d3c2fb8069007a21148da41719f8a02e4060819d00ee0cec90d819f0672133403283b71fce3fec8008fb502e23f621dbc0650afe0edc08c8e8f1d1a3a540b88e888aff401c7db832124ad0ede2bf8fd51e123f847d783b70b9a0c842c0457f8afe3ec47828fbb076e173418c858189f64ad22bfc315047e4b1458e44cd9eaa3d347a78f5b1e92173403388ae82e3173445740c19fca01dc8b892e91fce106c7fd40b9833a18dc73f80c100960efc7e28ec101723b0c2ef92d511e64af205cceb100963b1c75f83b900da13e42fb89bf07da211c42587cb23d23b142bf8581033e3ab475d813900721d2c0b887890a6e02e40dc84cd0fca1502762c5390a661d142658ec49d8f3ac403b833b24363b1c75b832109f60ce460f4637809618dc2ef92bd25aa0efc479c19f11e5495e27d8c1e91e7158c241860708ce4c1c35988bb84a6197231bc8bb242a23ca31ac6370b3618d2479c19f117603040ce8fc509063f0c0348e8300ea184c47980ab10820c44749cf4b1f8e298627c83e910961f2c9538f0691e701a41dc92f511e6297c5308e9309f23fec7488f0f0bee02dc09c803925e60faa749c0691eaa4c4c96e4e83833e3a0c08c931501563a4c7a48fb71f6a3ebc92b92ea9d2701a4875884f0fee3d2c7df92b11f913a0e7428e931d123a0c7468e91262f08fc18a84f90fe54c5652f8a61262a3d2427c8fb4a62b01a4875884f0fee4c4c27c8fd925623fea989c8490f6e01a47428f53016e13dc92480eca6231794233530f9fb23fec11f8fb4a61b13948b748bb80ee4b6c02584010b5212142ba857b257a486c19d80c1033a3f1412c8339016604540e688bb1e963b4c9868ad2a4fb49f47f0873f1fb54c36635816d184922ee19c825909961cdc3af877f0d42125c42c91e91e96019445d8537261e13ec9868a8691773f647fd900111763ed2987c2590a6e05b427d8b1d261b496c7f053098e8222ea96ac07722e103060608077013e012c96a85df257a158c24186070cba1acc23352b7833e13aa060c04b25aa0efc98481e10c1a4adc06081a7034a00b2985cfc3081a3f1a984d2d522e2012c2ef92bd077e067c983c5630906) (q (ReplayFast.packedGroup 6 0x86c12f53e582c20682532c5290a5629929f1c6530342014c13053e18cf219fc2e253df87860f04289461b843e186a417c813105d4f763b28554a7b7078c0f082c282c7058c37e84eca7b312bc9ebc3d5089506460c5819100594f561e88460901315a42ad8808a7a70c0c9d853d184ee0b229e7c3bf08c14f362b493431dd2161a9e5c55b27714f262ad93b9235e161a9e3c55b27724f168d78588a78718ec1fb844086b306e4146c7db0b0d0a26146835905114f064669155272606e434480df090d4efe2bb8486a77b12f42bb83f12486144c924c70d02ce49229ddc49d09094ee61c580c9035d4ede8289057084238f29dac41d083639ea881d0fd1cc610a4881538181564e029d9c383270d4d961b1835f043a4d929d8c5eb04154ebe10e8256859715dc1fe8486858f0b2c1b582c6a75b15dc0bd8514a757040c9d4c69905914e9e10d8338a74b1c1485a53a3a4a20b129d0d1e127254e7e30b822ca73b13140a3539b87fa12020ddc5710e3206ea9ccc07b04554e5e8d88482a72b1a349c9c5710ed94e460ab815d00594e3e2f38206a4eb16d493a538d8e220b44413876aa71704fc9c4c6d9099106ee0b6876f22a606ea8f0c0df23c108162f38204900f1f8c40353438ad24d0a9c3c26505154e1610e802ca70712ac34c810309094e063298260a6ff03e48fa537d844a48ba9bdc6810cf617129bbc56d26c5035606a9376a6f31a343b65377819e00b29bac2d906114dce2f292bca6e31c340b38338a6df0584275536d841a0c929b5c61304594da62608146a6cf08e480a536581fa0b0a42fc7d910bd23163d088c4a6c71c3c3b5536185364d7e2f38208a6bb07d4183535b897a144a9acc20f06494d5e1b48308a6ab01ec016535387fa061428b53518d060364150534f8ed6454c0dc534d86e20a729a5c4bd09cd4d261b5829c9047208c46b5347897614029a2c7190ed54d0e388876aa6830b4441041b182a606c2432c86511ad3d860b38e398e1a0cda716c21b058538ae7b08e2d00de01b47154e2d9ec238e40358e2c9ec3017c03080631ec1481603084150c0a025c90283eca34b135402091a507994cfe2f0933d8092081a96ac43725a94a5e2ef9296a6774c5c1778714a66b177499a533980864c5c8d5926aa2c301e48b05337827e00b209ec13d05c93af603d8ebc8013002404b53358c0e1adc3ab865aa4c71ae432e524ba49649aa907c03325b2483c9314e8380f63a0a999c5f90e964682998c46d08cd4cbe0278206a65b20ac1d541ed85da07b298ec5ed26394cae12882088daf1b5c17253298bda015c92b5327845e45d442053258f5a0242991c0530bd60c0c104532180624822337c66f04f94c7e0cc8336a5c300c402e92e08013002404c531d80ae4af27f3c2ad1fcd4c3602a930ca4b7094492d531b825248d298bc2ef262d4c662ee87570cb1485e2ff8031022e485a98bc5d703e14c562ec91d6a61f17f4987531388721972987c031023a4822985c16106114c1e305865ca6070b6419b47158e2a0d52980c5ff00c2046c90bc2ad012a485c10a52fb80fe496a979c619045d4bae2fe8063006204743d8c3eb240a024a066c7b1019949ee1f5927b23ad4ba602082ed03e14b3e035831525c94b162f58208a5870b641cd8336a56b150c28a52b187224622955c0d908c94a860bd8146a4ff1784103527d897a4a7a938c0430bb249c4176884323ee07c2938c4d5079949b627c840d07d916063038580a4b718342f09257908208bc1049175040d489e2f68208a00f0dac1505001809610ec0594fff8bda081a7fec4cd09f221ae435884a9fef04e405b80391fdf0ee497984cc9fdb15dc2884feb80ee10dc0594fe9809610f40594fe78bf2090410a4a7780c2090496c421789f2180418c821694e329c453b851d14d93f9634186c89eb7118c763c54308fd3af61608e938c264742741c2c124a922be1ce833690773c2c8e244cd80da4a8210bc743107502e643d858680d33ae410b84cd04a601d43068841062202e4201819f033a22bc0348e9285270a4c3368f5a90930e541d947b78b0e202443e44cd9d7a01a47e283e50172100c22084cd25ea3f247e38f4f0bee0fac8e088931d8e117c7e544cd899a3fec75e80b900d2085c3db861300ea100c058819f033a21047888f55062213e474183e88f6f3f9475e44cd9d7a0f9405c84411fca3af410b861300d202e420185f707d621243db804b077e0f9403a80b1033e067411782a701de02d493284cc9fcb0f942414fe18d4e3f327efc2d906093b0e30b822e9d7b3f0c7e382171d8646c430c8311017210c475e8fc89ea309e42e24ebd9ea2067c05c84031f8a067475e4fdd8a96121275ecfc11f7e3d2c78385cd00ca21cc980883f236613ec44787c5112a3f4c96782f11f9e3af4756862d0be63f32079c2331f6d03c6079800501e13d463a587451ea13f562a784809f7717dc2e692709f6f15ec0e14faf8cde3d6e05e827c9ea31cdc93e92b91fbd3d3e3a58fbe9787466c3164217842e3ae2479c6fd09cd230e3aa8fd2842f3eb405c8403033a23cc7e28f4b0772067c10b843d086e02b430290eb1f82211c425884f0f9647a43fb8f5b09f23c1c4618f4f1ea123ce05c8fc5033a067c10b88af886e3f0a10bc40302e2085c7a58bc31f59085e7d681710806019c10b88af1f5e) (ReplayFast.packedGroup 6 0x3fdaa19cda519ee15242a984e91b3613542038c62a85f50bca18c011008a0f2aa17cd83046a50bc6a4823f1add50be0d281a703c201d4a04802d07960f040978459088202caa16c1a5034e16f42df802ca8571a0c06e54178a9e01c4a0b54298e8621aa5adc4e516b5509e0989425808a02caa11c1a5034e0784041802c8b4715240d380dd00a21182108c2490131024e201809281d70764969916d042a084407585a302d21e12a10c5710371507e2e482410c6150760b687191a514bce04192f2a837200441854198346074aa0bc077090150561d181d2a827104498754118bb61972448c4151121481627c92049bb70f2c1bb854f06da154c6678ddb19ba045c653807300ea01dc68782c31aee35fc28984f9157b3524687836d06e6068c6b78333062a2af40728bb29bb701c403e807b00f2329c6bb8d491a1e35fc20a88911add370e6e18ddb0812107c6eb4dc39b6e370c2098dbe9bb7376c2038dfea81f0f04240540d878211faa05c1870e4a0cdaa04c1a5034e0efc025802ca80f1a64162540586ee0db40d381a3022611ec16254038b320ecc0e9534f8ae24d3aa00c50f03414ffe0c381a0a7f7153c24353f1a7e210542058dbea7e336dc2108dd6a7a7014c9e9520780c6481c91c48fb91fe147447d532582ca068249cc4d312714bde2a7847ea4d711ec09a400980620022894c06307d92d6e1818164928b19ac90c43cb928a333c1e58d831afe35bc3a58b5b194e00c4124842b00121e9c3d691b30fd2226c89483bf078235cc6bb85f7234144a63a591291ae617349359333234247cc6c78d490be217cc6c985e30da6078497b8d8aa25306940d38ed5225234d401685cf03c218cc2fc8d4896b70f2c6c18d7f1ade1d2c6678945264a4fc40ef81e11a6a352412c803b0b9e09142fc89330c66225444991b316b6475c6bb84311ae54fc61e58d831afe35bc4a2932527e21d2c0d281a7005a0efc1e08d731aee17340cf819d19e6343c27c91a4a7e3012c02480471ae634d4679824524e14fb61df83c1088d4c9620f8425262735cc2288d7aa53b0f7c27451f38bea1cfc31951798b9a173c6b980571a6944a602b80551a6a469c6794951834a069c2e09128879706942a481a707964a7401683bf08c6333c0d381a507964a7401683bf1ae600f41e08d77160625142ed837706ca1afc6bf840723e60a6c69a85d923ae210c3d78951194e4a946b74951834a069c21f8951019204cc8bc52a580c6090c04b51f3878235dc1df8d731afe101c01e85c1254a10fc653806326261cdc8f987570eaa363c6c984d310d54c4e031865b046a09446b78d4925d24ab43d28d9322da470446751f3878235dc21f8ca700c60efc6b98d7f080e00f41b2836d03463d341d991f301254ba611e8096a54b101c32e86591d9e08d412a8d49194e01bc7a68096a53b25140ef836506ee0a6c2df85db264a1a1a5adc1e11a9201bc30281df1a6a06940d1916d238213341f68d0f09e6065c1888d6f046e4a1a581c1a5034e4a921e5c945199e4fc41e5823516064ffc6538d731afe10845ad4f4d88421e9c3d291b323824a2491c8d8f0ea6364a5adc6bf0bb62d6c24c865c96b70ddc1b686070c1a182c6c58d49058a35dc03093fb2626337405b82ad25392c0e4a293f1079608d46bf8d73008e33cc2a4855309aa13a43f785db0a9e154c35f843f0cba182c3048d771b26144420384f718c50f2e9f88d73005e35fc1e58ca70092011c69a8cf30bb213541e7884323ee4ba46b743cb8796181c4a285db002e006433585c51afe4fc46b9802f199e10843f7846d1aee002445dc06308421e9c3d291b323824a249418d8f0da6364a1e5d3f11ae635fc45d8ca7084200bc6678b0300a634d42ec83cb00112c0e9f88d731afe22ec6538421005e333c67980091e9a1e9a45dcd7f27e235cc4a285db199e0ddc1b285490aa60124023829b19e613a426a93ff0d7e10fc581860d11752c0e6c5837706da352416293ed19ba0ab45818b5b014a032451b53ff8fde4fc64a28ccf00ae012c69a8ca727f24fc29fec7f5109a0fba9fdc1a70346045408b811319b94fde18b8b0aa7e3012c653802f1afe0f549f8860d0c1618246a48d771b2613dc90253f18096329c02b8d3508a235fc0178d7b023a109c04c87a70fd2365c35e93191b1e4c5c6b753258d7a365a4a2c9451b0e333c9fb8d730096329c02b8d35005e0ddc1b68d7f27e21054213842b1aee35ec6c1846f0c16472c66e805d022e4c9411a8239045e35229f8c04b194e015c69a802f27f24fc40f753f9848635ba9fbc549078a11a29fac4211afd4fce2018098a64b07bc99287eca7e31fb43d68008a7df4fbc6e984271bad4fbe20884151bd50d662b58358a7db069c0d193eca66318341174945a7de2512989c1a703464cc24a2d31306ca0ddc15081a506da15240d381a31b0e333c6c58d350506119c23483bf005a07841628d49128a0ab466e9331893e044a989c36506ee0a840d28549034e361c66793ef1a6a0a0c2338469077e00b40f08d49262608d499881ef1aee1f9c302806f22da08540d1891108ea127c66e80e511cd4c4e0f08d490b7216c4494823b1b061ae498953ef834a15240d38ed508d14cc62a49330a7db04b40894945834a069c4a2894300594fae110825e90d713dc4359282a7d318640419328a7cf)))) (q (q (ReplayFast.packedGroup 6 0x117c10b8b0300ee01c44678dc30c0e4fea467ccef1b0d085e6c3943108be338410b88cf016623841e0942304b123866c38ce11b863372467cd8708b2505a10bd4311b0e069c06e867d119e116468f821704224bda10bcd872862116446781a701ba19f434286591a3e1e340d28217005a334c3aa81a3034a154c2a7851106da0dcc19a81971b0e233c689891d11c2123c6bd48e18346238447f941d11d924760d1891d13ca50744cc4d139b0e342e22f8cef99c23372669c3650a9e0db42a481a32805085e1b2854f06da15240d194031b0e069c06e8685119e196439b845f19c226440d283650a9e0db42a483730aa6068c3ab875509ce0c1c288833502ca065c7ea8733054e334c6a482171a36345c6858d291a42344c20392ac842f33bc10b4d49931a23ac247899699df0c541908db0842f35546ae8d511a9a359c677840d042d347ea18878d06ee153c1b68077280a0b0c34f848499ef067428a4ce1834e0a6406e4cdd9a6a35cc0218cdc99a735647e28df71b46347c6e98df30c0248ca667c0430bb246fa47bc54f00e2121a467c1a7285522ee03e9404842b008491042118bb60ddc1b6866b0d66181c32e869f042211d410e82c28423153c45d869e812b08446c38215012a333c6c588f7119e0f2a47bcd8719a6338410a8d7711ee02542a7845f1ae63374094848099bb26446c381a701ba09fc14c8d350bb23372667cd8719a602546bd8ce1042a35dc47b80631322069c2fe930f24120fac6678115108e117c06e91b31ae60a6498a8d3499a700c46698cce99bb475c8d591be919f181c6cb854f1b3e22ee0878480812b361c10a8d7711ee08442ed89910d7e11446b984591afe00dc6bb80630a9e154c1e58ddb012a481c3d28f4d1176364c8b691c10c12233c32d8d49044201fc289873091ef102c2089312842b361c10a8d7f084e1084989421599ee01f466e83c119c2508c0408d0f1a9201840ec80871322068c10a8ddb199e026401880b7242e1e9c6c5846d026a0ff41fa8a5f141623dc75d421599ee0db41e08ce128460ddc03e82c31a920184108860b1b0e264466980970f4a45b410a8d8b0cd634c6359869e99ef0f0467094231a9201844c88d87034a069c1e5802d19a6117c0ef8d731a6a4fd404b87a719e746cc98a4ce180220f2c0288d7327ea00441e5804d19e6013c69a80511ae626446b792711afd11ce06d86868423361c108847308be33da239c4731b0533660ef804f005911ce23982111af611646c344738422338492e847300a201344c88d7319e6336466e805d241e35fa66cc9911b0e11ec6c585f30d4e4b7c73f889488e7497467083c1042226446c3942308e633648bc81a5034e016c030802d03be34c266cc21124ba11cc67083c12846021c4c881e704b63fdc04a805d19b111ce6c381a7022a037423991ab1b51336666c80949fef3fdc6c34cd9834a069c02d8061005a336409488e2a4bb08446698d8699c3338410851f7a4de3a12670c9911b0e35dc0318ce119a645e604a8ff78f4e39fe8d98da988b2117c6bd91b51ae511ce4c88d8704fe0a642398d3499c3018c6c38cd3022a26446c381a719c2116406e845f1af609fc14c8d73236a34d442191f708e533860288d7322f217dc93d4cd3806e117c6b9421199c235dc1e5805b1bb626446c184170bee4c842fb841724d208446694da58b9a475a6cfc66b0d6a1a7a67bcd83084635ca10ac5ff042a0ab466e4ce1879601f4041805b1322361c670846d08a2362c6b98d4919ba360c6678423242d33861b683cb00fa0ddc04182c30102007c4c88d871a9233746c18ccf1a1e35ec2fc803108524c049708d8b0f4e1e943d6866b0c2246cc8b6889b1cfe49746b98d93110a363c2e586310d421a7a4c8cd8719c226446534ce18f62328e6c182491add1ec64c882350a9e328c4e683cb194e33843048cf7010601ec3d886b32822358624c84808f63362c4c882351946273465383cb19ee020c6bb87b108063b3c35f93ee8f6317f44c88235194627346538ccf00620f2c02d8ddb0f6133866708991046a328c4e68ca7079601fc67b4ce199c22644653860d19ed338611a85db194627341e58011041200844c88ca703be0ddc1b683730aa60cdc6708cf700f608b4164866b0b8a1bd436f4cf79a9208f46b74ce186e6154c6518235139a0f2c008927f0bb600844c881df0cb619ec2e286df264606824e6c04f1399328e4c88ca727f234d255ecd491a6a08e4653400d801a05ca526ca4d197e328c11f8caa949b29346d482411a992936124823d1ac127362f38299040d26460ce819f285e50c411a854f0aa63384526843d086e144c4c88d771a1e154c2a484e91afe069c0d2807503c200b427c89cf19e613546b949918a9e154c289836d06e60ccc68789cd062a35fc6bb84f9014206940d38991132600b24e6c5530a9213a40d281a719de35746aa89cd1aa1293611a943119c2366c3c680b300e201dc6a48d0f0a9e154c289837306da0ccc1bb8315058635fc6bb8cdd09f22af45264ce199ee33843c68075025e0f2a670cd4d19c2366e097809d079533de6d28cf71a2606942a785490aa6069c21e843709d2366c2898d9f139b135427c89cf139a02840164ce19a2601ac0ec8da519ee153c2a980b300e201dc67085131b3e13e4302943308a2117c6d18cd3081a) (q (ReplayFast.packedGroup 6 0x7f418554af974e099406483850756452c416855d0fa21ffc6408b97050a1bf4a5754f5a8e653c2a79c683053d53c60a48161035a157464054ef8dea1d72a55c46927f64c729d9d3b307061ffca5554ed87e6110aa75c30506fa079c1318284a9d309e433854e787e211faa72c0e51dd9538e1f88442a9c33bcc9cc902aa8930394a2454dfa8e645e2a6ec56f22b5536e0fd830a972f05240b081ad035215740648b96a9b3030c0d754d7811e047aa6ad29308c9534e10d8da2a9a3057418254cf8d060a72a66cb51041e2f5aa65cb0501ca2a2aa64d2eb0059531e16482c5021e093ca62c1970341530e08a9474a98352940e954bf8cae1d82a5ec19d27cd52ee1f88482a97346c428b54b7830a0fe428b4e7f86d20dc473f4f61a4f63d840db54a98af61a64a5454b5a63a52ce2a28468a963194c363548982c20b6ca4454af83ce0c2aa56c0df277552ae41683aaa95304449dd54a783ca5132a4fd49b293e074a8f0d39323c25082a52c1811fed528e2a18466a943037c7db549f83460e740bf8337264252763b2827506f9526e1c882010df60c1aa24d1551006512441054998aee4eeaa4bc571286920d68bb8834a92b05f4906549380e202caa48c19f0615523e37d86450ec1523610086fb0615522e244847ea30b46143f0548982ee4da2a32c10d28c9521e0b6856f290b0e948ab81b6a90707d412c42a986b60aa419252d7821e4b5aa40c1a505b645ca085c47b08ea1102082c10b020951fe0ff815d0615501676d93992015200607294048fab20043ea5477a8fe51dc5a7547f869e0d0c61b547d895e3f92a3dc07f045d51e63808308a8ef0d1458f5475a8e2074aa39d183075551c60bf8ff6a8df455c1d5546d86163ffc276546b8ce21712a34c18103a5519e1c8837105f60a6aa32c107005949fe32b927ea8c722448405461841e0d0c805545f86e20d8c1bb8f50a8bb0dc41b18306820b0414016545b83fa02c4130545982ae00b2a2bc44908a2111aa2ad44506e20d8ca28545385ba1b7aa28c3070612513e0298206a89b0b6c016544b872245cc8c582dd0b895126157831b0369511e3e7915503715116162943d0591510e2a485a308cd5106028844a9ea3462c7a8837ca87f013c91a543d80f62102a1dd183075950e616e837ca86f0efc1e08440a86b03940dc430da6520c32a19c3f5088550c61be918b04ea1712a17c6d90b89509e03a822aa84702fc13e541f8ac64f52a0bc0db005950162b781b8a807126481653fb8932119a9fcc39d06f9366e0fa8d9b06094fd613a8670a627195498953ef895e4f529d6c16d0ade06da9b7c39103ea366c186535d87a24d560b084eca69b07f413053458d261b1a99fc2d902fe0cda999c3d109d94cae2e29321044e0cd2994c37105454c8638f87230b894c5634886950b8922be16c88aea62702c4988c1f504c14c3e1c88201260309c414e469787e2145a349c6930d2e17126fbc3971bed342e2048d0a978710ac5e14a5f887e297a4ccc60513312476127891ca5f717e4a0f52e980c24ba2952c41525494bde12892fa8fe7107c3f94fbb88123eea6dfc5671b7d33be2f98cee99a7493466952eb898a4eb2970c23f26654a5e1c8935c94ef10ac53b41ed807e07b2944c41125d549b6036926c9fcf01847f342d783ba0b5a137c1db04dd11361dd844c8ff70eec3fd527b8ae21daa903c575240d35662ba8d589acf15846b34cf380ee33ca6cfc60f1b3d49a63059296a4bb108494450db8bc24caa441c06d11051ce686d87390e821cfc86c4ff78af63fda68fc5e71a3d49361e094229fff015c7ff523384aa4cfa90dc08324353b7e02b8edea443455446685710ed606dc38681670a29485e10d922ea41f15b49a25207893612128dfc5611aa9461e1c183a4a2f315749dc51778ae2455446681b706321daa7fbc39f0222070a7a6c5690b0d3b4637e84ea9d774c442314e7f85b6362a716c21f0d2e465266bc5670ab6161a66accd719aa1552422c193108935662b08d588a07140c0db4df7a30e0eca6f9c56b0b12228443d868922aa48a406f81b89baf161c6e9cee90ed536fe28e91769b6f0e6c7164db18a86152c6d4c6fd26dd368e0bf839d0665366e1b8836103ea0a726c5c2c5059202ec9aa4d8787224d341834d7b86d60d7c6b9c6830541359e24d84669abb34a42334d59893616626aac4a70b31354603d922c9a5334a42424d4d8f4606e26a4c49d08cd34a6399807d08fd348637a85c486270c4c1574d1f809e0a641054d1b8aaa113c2424d1788b61552689c5e31289342e01b85cd0bee025c45c87a70f4a46cc8e083cd0a4244a25e1c5cd25121d145e14cf3886a509a677c5c92499338630b884099bb4b542bb85df0a3233662b18ed08bb3010c2ec83cc99a7177c2178083257a45c4581c56324f9297e30682530f1a12d432e4999899a49e4967491d80ea185c99448ff8dea0c2247bc1a5034e3362476c61908fd238644a91b31b49233e1e8844a8423010c6794095812a08446534217842e375c6e984191b6d085e10b8dbf081a36ea10bc407080a37aa108cd9b2862361c1088403042e342c1e54217814208466c3854f0aa6085c1e58ddb00ee01cc28982111b0635dc6878d7f119e13e452f48cf9b8611446bd840f084a375a108c217079601dc6c3821100ee23da10bd4311b0e) (ReplayFast.packedGroup 6 0x5656a4e869eab27183432d5591845a4daca13860d1c964174124909eab1f15c416c83352af2491e3868167248d460630491810e59338628b807519c156363449392ab171c3c9a755898d0653eaac3c4c30e3a1bd4a295585a6f651aaac1c7570ef156060ce8f7eaaff067428b52458ae230de9229392985f30dc3878c2eaafb1de41d9557b8d321de2abcc2d9066555de72880711dd955d61078e36a9ff53fc7285573919a483aab8c19d04ad55bea328fb69c47388c740811d1dc155b62a18486aad71b0c35b8482aa8b0e44aa255619c46558476d4ca78e1a532c9a78a8a9947328c653556999523bae6b882491b093ad658f94cb1d6a501418c8eeaaacf388c71081191c8555963808306aac7388ca02956184923b92aafce371d92045c74b555d9ae2352c11e8ca8aab72b947ae8319269d55667648e23047a3b6aaabd0a30e660a82aaacedb1d6a0c54764555387e235826cfcd9f0a2d55465a7954f8e224d3aaa6c3f12a8d552e182954986e20a6aa4dd49b1c75551e2bb847eaa8b08042ee8306aa87185c03d822eaa831a24241553f8c121cb2a9cc0710166004c08955379606065aa93c4c90aa9505e2b7920f02da49128c0c5ad0cb53fbe17d837c9a4305240d04717808a0a6a046d53713f227d4a928c5b0722023416c839507661c5c6908225044e3fbc1bd87630eca4cac2e2930f0ef13fbe8ba9481034e505c6ed4d21872a0ecc5738bd72a4e2b9c5eb80e5269e1c343878337030e322a38bd52518b602341ca82d92a6e2b9c19a8d210e2e2f5a690c70d04e20b0c06f934e8e2f023416c952518b60e5419a870d2a6e2b9c114c0e5269d0236a9b8ae71a4227e44fa952518b60e4461c9511072e09c41d995390ee654f40469445245216a42d986170452037c9a7871919160424975802d03fe0a74239829a811b30e4690953715ce549462d9511072e0e44a9e91b10ae209c434486131d7a4e4c42088d700fe01d43f181b702da322c2bb8513034215442a9926522e60bec8c0946680b746c4829820d18722d444f986890c263af49c988411db6234c02d807f00ea03844098f6b1c7a0c940b4808d011e1c5c7f79056aa7b09c4161919501be1a24a9dd521284154e61c8952518b63484a9b8ae72a220e5c1d982711872325c3bc8711269e4ea606f93a8aa2330e45a88bd7299a0394a889405068e549e64b8773263d544680f93991dd94c7ea918c94a52f01d44204d21aa4a316c4fc89f5072254dc5739297072a0ecc98f8c951a421de298fc1f507224a5c16c83052a4a316c1ca953715ce54445eb80e5269e1c3498f5297aa6e2b9c4fc89f52a4a316c61c95392a761dcc64a8d21aa462f5c1cb827122fe07d4a938d21252d549e0fa839104e20a74339809504b2465432686410cd6549c3b1944a9a4309c48bf804503ea0e4414e821f033e0c14690866b1cfd54ee64b87790e224d3c06f80e517ae0e5c34c91ceaa732b9c0fa952518b60e441d9836906d60e5c182917f17ae052406194970fba05843e88c810aba06aaa9bd5252a6b071c62d55339d3e391408b8ee2aa63425484886a3212554be3e881aaaa5b100c319529784c21d5c94b830b05ba0b6c02695271b1554ae13082592a5301d4916552783ea193432087570b8a19ac6c34e9380ea3a4aa92c3a3115d548e34694972a43454c9c9551f89a64302a8ec56d26f1546e13891cca61f1a0498751cd873e4732a8cc72503260cdaa8bd2650a2554569cf91c30456544e03f8516a93738d411d8e7aa6570b64a4d91750ec64caaa88c39b04e20e440fa821b053a46543598258aa1f525c573550d8ac6457aa66d4cd1871542e41583ac9c7305fc1ce8e38a39b1a648e655098e1a49eaa83c24f03412e3604780c9171952b634494acaa0b20b4a81c7d1035954060cc8ff6a9ff3aa408b8eeca9eb0aa43b454d38946112a995c2d922ea0e6c3b2932aa95f15dc90d48af915e530ca6988ae9b6b1bf4a3648af915e36d4a578bd6a9b31bf40b0830aa6df45e46404db5915e27e44fa811507224dbc6da94d3870a045461c83ab1056233490794c11915527e30787349a435234690830a9b6b0e4445789f913ea04546da936f85b2527a6dacbd7070a4dbc6da8ae728de525a9b7c38529e936d61c283ab1872534c5eb88af070a27e44fa882b105a23343e88db5192a4de4346920f0a7a1da464581af0e1a060406194d925d60684053809f28ca00b491291f49b6b0e1441687d110621fe461c868329fe06bc2ae8c810dfa4ccc9b78db518e6023c5a854ff818653f4a6c532987224ca418254e1810e0682a6ccc3916a20d0ca6694d929c2045c72c54fd83ea0a7aa6ccc3916a253341a194272055534e5eb88af070a1dfc1d5882b105a20c48aa88cd0fa21fe4a4b920f29e22b9c645948d03021a0c0d080871b6a1bf43a88c812482145c2ae85450a3253642344db586164dbc0f38b51299a0d0c12548af870a045464b88af174e0eac415882d119a1f449bb93b922f2322c29e8c810ed612f4386924103a522be08a877d192e50641c288af17ae53f461c82d922ea36d41a781d329a62d42a7ec3450e220ea441588cd26ee49ec64594a515cd22be64b8385075620ac8aa88cd292e4ddc5738c8b030253f43868711115e30e2a7ec27f0ed21a243468c95237253ee24e86caa9f3194422454f78df6))) (q (ReplayFast.packedGroup 6 0x4e5c16355cf897a57361e891c6ab971dfc83155c98bc61a1aae3d1690ed9571613b91f4ab87078c0f082c4ab6b4b5cada54f1848e38f2a63c3052ab2081a9c2d2d7058647d49c248af8bce1a1a046c08d115d4a2e38c876e811b071c046422d8f3e1db2091c76525150236a63822d02460e5c1c683b315ce0234abd8123072e0e341d9822d298e2b9c0468779071627e44fa82d902460e5c1c6958f1ec2089c3e7936f29e20c24aac86f70b8a4f84a74408d85b2048c1cb958f1ec2086c3e7808ca98f071ca6355c18d361a742e255bf86ea2c0aaded567246953ae25e856307a2139aa63c123072e0e341d994eb0ef2048c1cb838d15ce08b44fa89f918720e2cadc87cf26de53c404686fd0ac621dc275830929ee0c2c8af84bf09820dc496b82c3298e1a6c90c55b9919a5634adc408d871602349b794f11b6956e68aa88cd28420c7c06f95b9104156ee8bb87ceab73098c16454eb845a048c1cb838d076602343b98c39192e338c55f8ae70e220e2c06f927b11a21a643e887ff059253c41b8837706f253aa0c4c18f031200b2adbc1111fee3a7403f82c2ab6b0b1c9e8822500590c7e2b8927b063e06daad9cabf187150e63b19438aacf0134027830a9d3b0b241618613108119be05f866e9c47559c711811702363a72ad8c7d12771140636986630e0112ee38793770976219428055af898a1552ad6d14d2b570e0c1d5559ba2aa200c0da82af02ce55d61068332aac70c24aac91ad0e0155860ef81e5060d54661ce9518aabf4534907532faab24cbc182431d863a0aba7b0c57122aa23347b0555b88b234a2aacc3050bd60c22653c49d090a1a4465353f985b24fe21aed4970fc60d72aaac3070bce5142aa8c25904c201d48e84d5d893a3572aa7c49d0d9d1f56466927a85171f541455525841a0cd2a6dc15d29b5048ea928122aa1f127444454f5919a203ca7a8820a9bf0324a6bc2650509532e230944980a248d2091c12318b50c4e328876082470e345eb81c7024608b41328313059e2e5e132838b0f1e1f74a87431381920e2c04683070612079c1898b96a73f0e14a6f4123824622ba9c3c733002248d2457c8af18b54c7e2b184609d971bec37a93149d9315ec9dd4eb58c2a1cb21f1c2d907c5048e0e381228f3f1e7c46b4cdb8f820552091c123171b09f45eb480787161eec3e787fd024245e49dc93870912123c64085570ce64f54639427da63e2b9a091cbd7160a048c1ca822d04ca2b9cac79497041a201a091c12317ae0e3461c8b0504fa0ecc3b98abf95ce553c64b427d811a2c1461c838d06d208b41328abf04fa0c14573838b172e51243e7427d84ca023408a81fb246a2b9c671838b292e09f474c4abf960a0ebc7764a4d8ca61b3a189c7d5050909f63ee87e10f1e2014189422d811a2e9a091c1c704fa048c116838d05b20e545268a8b83320c12116cbd716a2048c06f827d071a4e6461c820f045a2a2ca028fad07661d5c2b7c2452029048e091827d071a2f5c5a8856f07660e545eb8b5104fa08b461c456fab062b9c0728edb1d720914772422d871a0da41d7830502c2336c116939f0b6a16a43068eb48247071c13e838d0ade0b641ca830502460664526c2d92af2550c19b412396a229342b78bd7160a09f41c682d9060a2f5c046819f157e388c24484a30245201e40382ae824704845c681228b67128ca7c456f84fa16cc06f8bd718722d449cc856f15153ade63994d719c703245d34a8b841e2a2c805819d068e556a2b7c38d0ade38922d9c5b317ae30e45a88ce3045a1834a1395609d6b1d7c3804ce3841e3b222b7c27d071a0da4182856f27322f5c61c8b5119b7067c545c20f2aea3eb4121900a8adf09f41c68369060a293404685b30ade0834116822b0c1a4e7c03f94272ac63ad22b7c19f0add29360e38115011a09f41c68a4d15160b64182815d01ba006c0cc95791d860cda653c49d090a1a542e293e115f317a42304a8b84fa16cc526811501862f5c61c8abf023e2be4009801102262a2a57cc0c3011a2f5c61c8abf023e045491a80dd00362a2e1158af92aa22a2a57cc20f1d96090c75b4abf8f764554a874a4d822a023413e838d06d20e54182815d246a037400d822b0b660e5461c81992aa916ce5828bd684fb071c13e42fd8a8613a213ecabf022a17ac0468207002600440898049009e2be417e838d149a376c1d987792b061d4419a822f0b6609f4aac837d2ad2532a526cabf022a17ac04682070026004408983030092013c57c82fd1ffe0e345eb8b052aa2293411785b50b661c0413e8b5f06fa154c2a484e896bf15442a384e8949b0234abc8335030e1b4c39586370b6609f46538a4d16be338c1be4b5f949a2d7c66d837caab3376c66f837caaa30e34712c77307652d7e11f823d1c492afe08a808d0bd6081c024804f0026004455f4b0581ca2b9a57cc115072a0e6455fc22b022615ba545cb1f1516532caa8456faabe15bc5828b5f01923a6411e8e208adf557c2b7820f15f2532c0648e808adf2c7c55f80e52ab1140e25d856f0a054d9eacd8fc926ce391aacdd59b0482091c7d655a99146225aad3c07100ea0b0a9bec18326f956961b882fd0539568e08b8e3cab430394a02559f833e095a9a4d34907655676728901f04723f4aacdce33047638daaccc39103fe1c5aacbc6130d3d) (q (ReplayFast.packedGroup 6 0x23341c286a10e6e30e490782d1067a53d482c905b20ae17d42e4853523d618bab05c7d110195816a9a8175011a302c83195f9867a30e2aa7c6832a9d56fe8c1880c8ed305fc7db4175838e05d43b4877eab6707dc05382608ed302340bf95b31816316c1c483ab105620b446687d10eda1da440685650ada1c346409267191556ce329808b0d124962ad4d5a90ce9496624e8fe482eb022c0ba865302fe0e743419258ab37077c0f08258a4b31b3c92c86c6a57707e4384525988ea3eda15ac7250ebd05d61ce831102fe2f5c0d98f7f192a1a348588fb701be11ec23a9081211e01b424792bb056a201446a951d07d249640ba42f982a60be2aafc1f701b60a7aa88c5a90d3d52f616f8336a7531a3485853a186960ea243ac71910e9204e3888812a71b12fc39a536fa46a06f4349536daabe0eaa9a2c4af0caa1b3a469c2592742097a409c34105a215c493d934f271a234c06f826310264db41614eb7a436493a371c6e30dca169a671c60b0b892e5e24486730d951f7e41695aa8f7f01140d04693808a01340d0408b822a2d443df808b03a62e9c6718b97072e0e2c5738571274630e48c7869328424ea41b195e08d27023460582d113f227d43ee87df0fc61f4440988d726de1a4c64b871106823ada349c6530d25463e61c8ae70ae20e5c0468c0b0ee6325cad9934527192e5e5d3808d18162b9c5eb82650716525c5cb87dd0fa21ffc0d4880785d60a12045c7bf022a022c0e94121a2ae4eb2045c7bf15ce338c5a88ba7192a201c5eb8397071627dc4f9808d18164e8c61c94172b72322c3dd87cf22f24dbc0d48563097a05248e395cd09d63b7c639848f024a0484043808b01c209843cb9583231e21bc84d87370a69201e0729511100d4d1613193a88d271d8437986f90d264d146fb821f27c1528632b825ea7470e6c10d94a10fc6235c93d93930e1a1a249d154a18ae250840db80df02ce36dc1b89216957f52f490b48318736566a3dfc1c719c62e9c55f8c5b0716023460587bf18720b4419e9187105620841318265239a2f5a3dfcc5b07160eac1ce838b105a20c43e887bf035205240bf81a1010e528408f4abf974e071c55f54e18db657e255fcc9518b656ac415882d119a1f449dc853d26f22f5ca388abf18714f5616f92168cdf130425f82e485770aec33753a180924ec2193c719064e483a3cbc14b029e1e5a75bc3250ede08343448df680b7071c02d4b058bce58123fec22505850a2619482c280b72c1402d8395011a3adcadf83b11816325457383892c162e9c67181e92b361eec3fe8289050a4f5413194e127420482b05c3952c15583e2f08208ac17023460589f913ea1de4a9e959b044a089c3e7880d1902582c8c4867d0d0a4c842e282e12c1b1bcc2e9560b81b6034c01691c905be05e49b45609818640b2b03c19f08954f563398489091e1a94639939311a21f449dc936f0aae4f52a70c571011a302c1c488d111aa235c3e887bf0fc606a409281b70292059ca7055bf811a302c02d839507660e3c5d38ce303d23aa41018fd2a80b0324a025511a2aa508275bcb0500b60e540468c0b15ce3adc3b98c97069a544413893a9269e5084386870f0fba322c3e88187101a0cdc6408f9186e656fa75bc08d18160e541d98363071e54441a68c97275250840468c0b174e07a467187dd0fc21ffc3df82891d6e19cc7c8560580920822acdd155119a3d841b891e0971b1c940c384f125e6145a582c1c7160a2e32a6fc5e1053d2c1602d8395011a58146058bd7174e54441c4826529be0d343fe8c970ee6071c1d98ae7160a0d84acd54df83d2537ab02c05b072a0e3c1d98773233e325c0e38bd715ce0394a4b934f0fba1c3438787d1191620340c3857724ce3202b01c1872c0315dc93355b78d06543a8cfc08d1815016e02d8b50957f483ca528c8a80b7016c55f811503a6467c1b1835f2b6d57fe2ee8708957f016c046838f157d53ee34c94faabfb15ec93355918df21d8255fcc0b18720cfca88405b96a2023402d8be12a22016c8cf81152bfa074a406c3890aba054c0d6405ba33e20340468397181630e419f951104e22afc6b78d7106fa071c3bc82711872023460582d115ce54f4a0b805b191651142da872125d60b9255fc773157d54466058ba719c650160f48e9904063efa55fcc39072e09c4adb839727522afa8cfc08d2a222f846058bd71872533462d8385075220aca0280df233d5446a8881c715cd20365a8808d101a5642afec2712bf70e7cadb480dabc202344069590a44f015c913480d811a302c61c833f299a2f5c1d9940507322c123e9c7d3101a0bd2afcc01505c957de2ee8702ab23418c5f0d59117c20d2460b5591867e0d0c5f5519f841e0cfc1688edb20165644155882085f3467c17c55f58df21712af9c6832be30a8414e80db258957be1e183bf09cd3226027804d060930be61786f18e221c6464446ed8faa20aa2cec6f10b3a1bb2af6c57b23ea45ec016428787060a1aad1ce992b463b6aaf5c6530ec157a61848053060d3a1e74b83151d0d579e013801901b953460fd94d0abcb15c40db55e3833e576aaf0c3970765577e251863b07e61112aeec56308d1576ea6380490609576634c93baabaf08fc71d55d5890a121c24c850e8d2f1c3434b55d387e2545e2bb9516aba31a2406f82c6a72f) (ReplayFast.packedGroup 6 0xe34b6686c92da20c1402b844aad9b1af4b6656d38afa1df2b65c2db2d955b4600b82dd27c15b3e32893d8aaab51f49f091ad2aa95b36b4094d4ad970dd416e9526ad93015c7ef8196ad8f48ac28856c587be48d2b61c1df03c20972b56c1df2d5947762b591dcace742548098f731e5259cc82b56c1988614bc62b56bf98da14bc64856bd86b2243ab5dc0d700593a2616d8e88a67b179c99e52a185b64a82b5cc6ff060d174e37b85d2ad6f3ffc274830309cd5ad6009801102255ace1c88308ad630c2c1848391040d50c61c89430ad5f0584b4f56a986b2424480990831c8a10a4b5454d5a9aa1b228a4d149075551660269458ad5b078412b56aba20e448420b8e6cad53090454356a782ba0162b52c077009202ca3edc7db036d0a362b5828d036d5a8e0249492ad43159c2c3569f837a0682b4ec15d02ae5192b4dc0b108890c361c8805100aa0c32b4cc2010bba361ab4bc6bd0c925a5695e8464ad2724a4471914b12615a461c281aea02b5a448059015049238dab48d6911c8e08fc71e5691848208f482c566bacd6315c2958c4aad1f1714ae19646ad1b055c0ae92d6ad170b6c0ab8146ad1306042894e879d0e3a62944d075212a420c74f92891c895a1e03c807b2af151368c5944d06f95a164148588ad070fc452eca6514da14bc52e4a698afa29c4292852b14d15a06644956724a6178c2ee86c8aacb077c0f29564acff01e403881a0acfb2bb42958adcacf707d412b55658b8616c4ab25679a122391420b9074acef15ac8ad566facde31442948c46aceb404c18a8f72ace717fc45e5671ab562a7ab37c52f0a563102b36c8870f420eb257dcaf315ea14b457d4acf8ad6159c5678ad70a5a2b82a85d1552a1559ae292851d18a159a618486d328f35564a3c5667870628c2b32c5250a5e2cd28f0c8cd22aa09c41cd91e0acc72034b30d28d2759597e00e801102c957d637995f49113036424f8888a307460cad55169a2d24dda102c07f0a25080e7ff820504061192b2ec49f08c51f4e0a987d3101916ae8f886070b5557b637395ecacb712f491056598436040c161565785a25872b2ac183044a0ce2b29c5db232d53d6a7a8c0a9df33b741974ef39dee3bcc3a48ef8ac8f55d4b2385c4aca3179c105564f80fe4742ac0c3152b01593618a8f7e97c33b7c10585e708c12c7e5f08b1f162a0cf459555f9abf2302ab25c6a9211d5926011801d022550be8bd942f0aa9591e10a8027022559162f48708ac8707a47df564184b2095c0588658ac7f0bbc1768f2cac7b07ec05382568db71b6c17241b1871215740d8563b8bc61c22b1cc2ed1fa54f560bc93d4ab9745a490743278dfa4c2a045c16d064d016e0468c0b0116016cae5834918b5204e1c48812ac6f0fec28b55dd840a080c76f95dc80b7022c02d8235011505060a086d6ac6b20acad5563380a60a6ab18c577244158be0c98ff6ac5b589c384408587fa0212b15c3810755588638e9620ac53130c2aa56278e3a130c28856259c8a391c2098e40ac471c74390937aac431c849f0561f898a051c1ba8554a3f318548fc561d84ca0e1c3c755258b52179caa85511870e204a923c39b043615c490b9247066920168cb866b2a211f863ee87e10f1e20141679525055d586e8d68708a7b707dc9ed561988ea119ab0bc1430aa91c1e2f48706ac2b07e412c56138ca6097aaf6c3892bd958462f48700abdb0be44065575804a007c089435b86b60b3caba82aeab730e3c1d954f58dce32029edc0db053547be36e84c505c9022e0458b50a31f1c44376408ba31e022c8f7538585c20cd2906c21b073654f28e7c2d105ed47362a184848de3086c1cd919482eb131c36f408b82ea022c13891cd239e05d4045918f022209c46db877f073e40f461c872f0de1473e0ba808b27b6463c8e7839f04e24e14af681f728e256e4161821f04a253d42e091f5241957b60458175239e4e149ed8367073e068c138829f2b720b0c10e857b1fee067481e81770332098432b921b0902114422a80592bd94e169ed8367052a4e129edc39f02224f6a9c2c111270953d63bf903d0e6a1d7a9c2c271073e0b0c10e81a30af63fdc0ce903d02ee098432b921b01a6036c016848108ae45ea378c6f1216d473e4fc94f5011605d4138829b03ee07e40ef9189073e068cadc91cf05862514a649384ab7304440ba54f5811605d48c7951b02ea0e7c0d1877f2b7227e4a7a55b99b32462aa7ac175011609c406d80d3241953263b182e306f948361cf8ff702220b0c10e920ca31f05d404581c729920e3caf094f5231d553e8aa88cd23c1463e3bc808d18160e248c754c9811a302c1c795e129ea30e48c88389072e27d44fc8ae72b72505c3e78c8b101a32042b194c9245257043b1871d0de649f41b985d2a99312f42b1810f021247248af91c70ea20f7ca6454f5a7462b9a945c657119d05d60ba8b50a33f0e049d04d5d870a0eaa13ec56d251505d60ba808b04fa2f5c8cf8115192e2b9ca4b95230fba1f8c64a87d111ae203464086830ac64ddc9c98c8b0d1215dc6ae427d82ea022c5eb811503a609f432987732a9d05d65a88175038e1df4a7a560587e21122a9ac6cf08ea1b1aa7ac175038e02346058c5b20c60d2c64b417597ae05d40e395352c0a1dfc329808d070a0eac415882d1816022c3e88683101a))))) (q (q (q (ReplayFast.packedGroup 6 0x81e16390951c8a41a48488ee32026108c1568241160106ee10386b50d321a5434881bb07221404530936f1b0e0804b2382dd26152986b578501840e1ad435b86bb0d321a5434881bb157e1dcc9888e830ab60e4423e847b075e071caab80792d0e1124aa28d87053e569428080c3060a052428b8a61159e2b5c0d593c10f9d55161c88201263a591c23084650a920a3ca1c4abfada6156c10386b703764c4474190150d6a0e4415d847b0d761a242be81d3020e043422488e51d965a74a3f8abe91cb239449a94d5891a228215dc1df2dd106ee0dd82070d221a5434c86bb0d6a15f415d87732d5e074a15dc2bb0afa1df41c683af038e510c98f83dd29a94dbe37f86f72c8d2afea53830895031c7c3ae41bb8afa06ec3b981d303761dcc103847b0d761adc35a855b08925b7c1308e8326de5a7c80a846502ba055cb4983bf28c906ee10382bb08fa1a4434a847b0d321aec35b86b50d12037cb69838d075e5594987855b270e510c2338465287215142a39647157e55149a685ed0bd23af48c6830b202a052454085112cca2b5c59181bb16915356a1c9646a61f071cb694abf888a0efc1e985c4840f1274b478207157e0e442be877d29aa09c49878397058a1a0c7f2931f053a18341e896e0a9ab2afc34194d4adcb01ecb7254d5957e081ca6a83912aae0584b3f56f18a9a11fa55fc49d157d5b163b981d2ad6f0784b4b545186be5142b47c77329aa3b32aa2c2d92d0e044c0d380bf06f92afea6a82070afa5514b6281d3071a0ebc0b0810f0d9219cc04a81a10ac619fc33c8abf2d1e0b6ca9b568f86120c1437b968f0a961534b5b837d1dba097ab47d40d08fe5a3c30c83fb04be5bbea778196957f0b6455f8305265e3ffc23156c58afa081caa294d503a60e341d781612aea5ad4b2486c90ce602540d0967f0226009c05f943927c254dca63837d04be23b62a688ecaa6f0dd416c9536aa8b081c35e85631a925b1498f54ef802a0b6c0ad94c6a9ab5abc1034a0994124f345084e8989823a222e9c2dd0ba54fe621190f8a4a7068c9fc48b18ab622c2103c2070ee615f40e9820724a615ec24e940d1fca1d5c35e8d8703be53ba103d253040e5b4c24e86831fca0e441d794d52d3255141389195053a1834b70c1f50cbd551624e8fe50d065ad4aab96d700fa3b1aa6ac49d1fca0e442bd8111020e04340de940d08fe53540fa864904ae5b848e154d59fca182c341839129aa197cb4094a72a895bb602892bcadd70e440ff947f2b4a0c12aded5bd21fe102c88856e983c60a72b73d5bd1cbe5a562048e66ab7b105c21190f2aac7311c9e68c12a4a712749298773040e56f435e8ecd0af6503423f857d29de077cb619562ab7b1b24b6f86450eae0c2cade815d2d295b7e98e943f08c95a9e98e8464ad2f0f0430c921b2b0e1712b3cd31d08c5515631c86450eae1af4a2881e506e251aa929c2070afa51543be838d038e12741d796df24a65a5cb3c86c92d1b19cc04a525383f65344a6d96a70bd2494ab3cd6ad093a5a5c364825f26e63b747ad943907825bb2950c4c525412a062b4858710f621f48aa87d1284206b41c58a80a8ab15f4103877d071a12741d781c72dbe5b9c33986bd0cfe5ba404a855b01be515457d8a652dd622c2a2ad5652ad2405403d96791dba50e41be870105b251548d885b71eb65a3498e830aadd315f4103877d093a0e34b6f96e70ce61af40e383af2dd15bb630c93e0add30254b748a2521065bae2468b3cadd355a480a8edd06fa0b648d89288adcf127423394d51d8d5b969cc8ec32605563eac78a0294cb299450f56e3830e55e2b3cc22f0b6a01ec11793990b520b64380945094c3415c7b99015202659e45309074adc30b64abc833704a246ec18356dfad0248d2b6ed0551c8608f480856db8c7a4742b6cc5dd0bc20c1ab6bc6bd08c22b862ef92bc840f081c32a931115c15b362ac8c5298af1c4438c8c56a9df5a74b4f5423870a40c2570c2070caa128c22482070caa2b8413081fd2d5a128c3648673012a11e41f983c10896116c33c92e7a7c247e4a774ae1840e19542518449040e195425186c90ce602541e083f32da60e34b56825f0cf24f8431d9439056e508a31dc395072e470a103c2070b6618ea186c057061918ee25196cd1fca4b9cb6684a3040e1af431d855b07223b1c06f83af038e119c23f954d018615342a785652dae50f48ca95572cfe0524b6c8ad7284254bc3ee4ad795c214942958ad695c32b6c28e8ae0adb3161ca97887cadaf0e448ba96872aad4b9e25182070afa4b9c23f55a587225692b6ac07b2aad5b36251820708925b3491a84a3040e3b1c35e93faada30b6c0cb56cd840e128c224857d040e005c00c84a30d7a18ec32396cd29d2171416e877d071a5b4402a805706095b46251820708855b3697796b4ad93288c9e68a189baf15a46eb490f9276243ca0b892caaab0054b644207894615f4aaa87730ca2112c36485e52d9e51f410395638782074c088969f25e65a749b3893eaaab0fc41f984790782128cb6696d3071a5594b6895630d7a112c22d96cb2aa9558eb6883f100fa11e41e084a30d92191c9499562ada3493445d5563871a0ebc0e395630a8e119405d92350e66529c8b95563aaca5b2cab181572d1a00b4aab80bf28a250e438056cd87e60f04251815d2da6) (q (ReplayFast.packedGroup 6 0x19cc04a82e702524a2480a855b25ce2e349ec94c728a20f0445496cf005a24ec0dd96bc91534054b7984010e4622a2973c02914ca12ac97385772b0e503423f83fb127e4f82973c02901fe040406f867f0cf212aca62930f271e5364b79844927da112c1f9847908b6243c9735289aa864bcc9cc881d08922e349449533aa6631b428e8c66aa67148c2948c7c840f00a425586c914ca120c8e68fdd026a4bfca358da908be40542258206aa174cbc4e0851d137953460ff8304a98f055c0bc81a0a98b0d64548546b826a4bfc22f844b2435514622496f325114f660b086fd27ca536427681791da94f3eb7996a8a68f0b64a288790a65f148c29489cea61f00540ae94c4a54336c423f5011a5da06ba532c57d14ca1df27d7d50b28413ade0ab92a0827f04fc0d04c379c8608e48084afb919a4d0a57cc5df2dd929960e6802892a338fc806823d20a124de072835891cb486c241485d8ad64f2242cd6ad0cbd0c3649d81bb8a3a24da0c7c54d090900a624e8028827715dc289402990ba0c3409d81bb11ca0ebc53286b510b22544927848108c215dc0148161261a4c746c340298d6a11842338051279e1a4434a81a1031e00a457c92bc92a30c341c886b505761a6498881bb07824bcc80a8c3712a205740b081572de60ff4912802d01a60a824a8c3c107220aec34886950342063cb75808106a256949509559244a00b42e281a728712166186839114ca1ad415d86910d2a1a64344885d11ca4c441d78773027606ec22493ed08960fc41fa847725e640542ad83d127b20f4c2e2876305ba25441be9225098e055c0a3855502ce117442c934694cb21747f2830c90c30e4415d8ecb031d21761868391027606ec2be86b70d7a120c8e682bb0782182c0e9877310ba5a64ac2930f0cbe1d8ca68967b19a6118242ec1bb0d6e5b22186c49d06190f5e2a58486861b04ec2be96c5061a15f40dd813b10ba1ad434886950d321adc0b081a10efa0e341d783d700524a840c2818723a2097c2b1944308ce54dc997402986a2493c93284eb09d21bfc37b8ead077e085490c85c50f2200a40cb43d782c2068422493ed08960fc41fa83d707b22184b61825f262a1bdcb684861a9de531c16c819690bb05840d08483239a3f7404084eb09d21bf43be838d075e0f4442e92ff0a1e020490d825f0f225bba42ec48325fe45c2186c13b0afa5b14186435181021002186c8610d2a1a6435d86b50d125a0409d81bb0afa074c1d1838d075e55942ad835128860c342bb848107820ff442e8faf28724c549a6822f202a30dc5328afb0ad208b261bd0152cc92176232931d04c208bc80a93471c462992186c6b50d76510c34a8699027606ec42e95e71f5e50e400d9315269a08bc80a830c8037006c00880dc90bb119c75b946a86a3559434c86bb0d6a06ec350840308924fb422583f128860f4c98a94391f5e563c17396f52a66555412f91c306220d4242ccad70ad630da1a8c351092e420a1a8c85910ba3b5c3d7835101323952430c49d10c12bee9dc8afaae031f6c2c456d183420c2403f82d92da15556b7a9533144951ae80a825f2de64d1ea99946a90c32184b40813b037615f4241934703a60e34aaa845f25fe486c80a825f040d55568e6846325fe4dcc00880552aaa0682b7fc6190b894d1eb4086c890c35a0409d81bb0afa128c224844b07e20f940e987730d92117c9dd85652b1e54cc4308a7f0e1e29ca430c55b2a66161c43d886114e64d1c53756fd979e14745e956fb98a6147462c56f995c65bde28e8adcadbf2dcca0b8b80ad0304ec0dd857d0d861adc35e91cd2dbe074c1c687731a925a04b6b56df8d6e06ec36196c98906473435e842f08c1563e7118a68a61f0794987546bab1e5b229b7d2ff08014c3e1b882dd28d52afe8e9851091cb04ec76645b384f619c20c7c3910576361c184820126dd04ee55f88e50d761adc2bd81bb261e04ec0c7881d2dbe12020c7c1bb157e1aec2bd8481157e1adc0dd86990d2a2394988818f202a4c3c09d83910d6a0aec35d83c11d96361c10093152b0e0c36b79966482770e4435a82bb0d221aec35b857b034616cc22583f527da3b2c186875d1b0e080498a91f905ba0c2422e82a106d6489409d8fb6926724cc2948936adeb4244722824920ad081e10396f3ade62ccc28e8b34ade714a42918b3eadd31bec10085eeab0b171413a9584adc315a4aa256959cbe5a5473956df8a1e4f92b69c5a9080123960dd88e50d6a15ec3608484ad5f0e2c0d64dd38ab6508a472c49d11c92b3e6e9858891cb4c3c47286532d5a097c9a68a810af606ec9828acf09015a4e1c28f0987563c244164a81894611249f686c9260a3b2c34892191502470ab47c5690ed5239624e88e4aa8b0e1478c4769873a1da2472d30f0ee606ecaa2855b2d1e1b2498286890d2a063c80a969311ca3b2c2ad857b0eba12042878fb706d20d7c9b58fff08ca030c18481490ad21db4a97d52f11a15a3e2bd86b70909180e82a8e4320224234301908aaccb420c8488e451dc610a408d8a1caa8b4c3c3b981bb0ca21b249828695031e40542ad96930ca2112c9f68fff1d960c2c9b581991f6d4dae1b4835f060d063e9b5822f073a063c7db536f85ba4c52567d1c3108a486a454d0571c8a404c76988a921312afe0dd8ec894c30e2c280c5691e31) (ReplayFast.packedGroup 6 0x1d4ca4841f3808607ca2ced1e9116a14d42ce84f325aa447a374c5e10eaa1ba47e981eb8b4a19342ef85db0bc2192c2e387530eaa1cdc0f5909320da416ca078407046e392483c901727224b520f5c1eb03d20a0c72a88a30f2a41c420c909a8f2b422c3ca90669cab4edc1218e3f1c9a1e561e787950b39228e72a83cf114620fc84b88b50b3939568288e9b046e04c4022878d2019228e20383cf107e22d42ce907d19e63a92374c5df0ea61d5484d90b509a641c233bce3f09a639322d2c57f0c963124326864b167a1cdc3aa87530b8e192c2f085db0bbe1934755834921ba43b486090e71fc6395402181e9079a20f441f88a3116a1ba42d286769d57171c39b8bfb1fb22cf41a18eab184d3f6686e90ed21823f8c72a80430b3a1e541e64eab8e1a1c941858c6d029253642b6838518ce1dac2ae950311a13a3628e8cd69caf445428791b11f4a0c548224e55aa3e43b2729c51f213532ae0238a75893e02ca2c2c1cf14f915fe32287530eaa192c7558c770bc2177c0d581cd14fa32ac72a8e570e4a323c2b6857f190a13b4a6c81d10292303c53a8389091a156c9e081ac8aff3aac3a987550c8a192c2f081ab039a32ac72b8725191e15b463b8e5514fa394c2ae848d0b0a21f43e893cb101a2eac607838f0afd395e61e833f28a2303a72ace57191e1c9461e833f181e53640e88c850a5229d2655c6450ea6176c3aa864b1d5631dc0d586090bc2177c32681cd0b5a395472b8c8f0e4a32aa72bc5231ca7074464a4cab98ee29f404793491d1a394c6558e57195a134ca2c8c849d1b52446078a7d284a2eac0f480c91d19395632287530c963aac63b81ab0bc2073453e808f21b23f6472a9491181e0bcc0cf8f349d571d5487490dd21d243543aa85c70c9617842ed85df0c9a53a40e681d114f2122c9c78eaaa1d3435432585e1035653a40e690e92a6e074453c55378a52148c5378a7329b21c94522833f14a543a686a87550ea617840d581cd2006090c73c9491227a0bbc52250d583a254da865c1c715713aae87390dd1cb243548608fe30a52101c02190cb079e33cc236883d1d5643a445182830cca19daa9bc7550ea6192c2f085df0c8a06aca74808f00b65144728909b216a3f4c831819f0a520bbc2768c02a9d30734533870d03a2071c6398ad50922156ca64c56b298f1624774927aa98b15a42c4547b8ae64d6aa35c54b0b315166581873494eb016c53a5455833e13b2a12c01b284951461c6936b0765503e1218fca9d2b3a5429b53ed8ad22b3a9f1c56309cd4f667e2913105de43529e7d21b27231c948d8538f884243029a4c38f26914d2e06c829ea357010c98b91ab079d487e90f859c8357193432587530bb62cf43228b530bbe4e3c5a8848b26964e445a2856309da139c0a484bd08d22d2c06185670ab606ac9e0d1af0b094e465a88559167a4d2c3868dd6a71f1d546ac534b8a4614a45a58b450ac64d2a9b7c77306254c2e16c930a9cff0b74ae08e7ea69b0e041a59168904f09944139378a68f159c2928586a66f0e240d6530f80f64cc2973d36f0905342e0318d0aa54b00d49524207870a081a844c75121114afe08495c482eb0b8c0ba50118d3653a2777c377012a19cc1b282a09b17570c6c540eb80ca03aa765c57127812a0605393e294cb0e14808493b834a5322479c5691dde161a0b1c6fd2bde058c479933709d924ceade96ab10c3397c20d8e72861b0c1c0ddd30d0609035e1c581ae805306ec35a802909560c3407f80f901ae299443083bf255521861c882bb2722218206bc029095606ec35b830d01f203fc35a80d704be098475e94c71daa24ea454c187257d035e01484ab03761adc186847b089211f407c80ff02021a5434c8e8314ca40546da855b1d965bcc4998eb71502035c454802c9d9715a42c3887b27822a42540c02903761adc1868e83202a29942ad81011b6a12ac23d844901f203fc06f86910d2a1ad49e796a92b0e3adc4998465077e17141f0802c861b06ec34886b70d6a00a4255857d039a0c34b61825f269a09840fd877d15025a5c92792651b524af4230430d805212ac186890f81b204d2186c1bb005212ac09a8a6525ce071435b86891b6a156c068930f202a15a49a385871d965bcc487844927da531c1fa830d00593b2e2bb8eb72c0a1204a0783fd126600b2487c1bb005212ac0e286b7261e40542b48a651b6a156c3448135268e161c068890f2de611249f6844b07ea3b2c7ff945906154d1e43d88cd27262a42987ca65005206ec25581350d32030c34a86b70d120784117947b0042068476581490eba1c342b4855b2a5e1d9a973c019002e3b2cab34db582c236d2950c1cd0ef94a261af83369153008411790151281081e1c58b888377299401484ab040e06ec32996c32c264e0436481fb115203fc07c81292542531c94452a1805a3b541e08f5aa513040c8e18d5108923b1c40e81292cf122a6a358482840f12ac06c8fe50d06119414f865111124c720ddca65005212ac0dd86bd0ca218e432287550eae081c080810301fe08bc944934711514a2631c80290c8a194435e84ab0aee561ca06945506c60d941b386711606171400b92bd127704a423248a98ca245c49878ec725425b5a103d1cd1fba04d42308da901ae4af20ddc02909562994364820701f203fc081810101be))) (q (ReplayFast.packedGroup 6 0x100c03b854d0aa2145420085f107820de41ba846f033e051c01691f508a6360420f8dcd1a32354c6ce8cfb09f622f26fdc46d1b79377e39f874b1b65365e2098d809adb35b420484131b8135b66ec841f1b7135ae2288e129a8f09546c2421384aa084c6c24d2f833a3492109cd6b049e095411a821299bf1d0439f8da6842745b41b783751a9635c42fc89bf1a2234bc19a8d95062e026c943821300ce35e466f8d711b2a1d040248d811a8e35d42f684310a3211ec6128d8d0d1a207461192590415351e152819b19e934be6b88d47112a46cc8e0876506f615342a381df1b0243ac6bc83c10c2a47e46a285e70bd635d46c48d2f1b21351e0ef8d469ad7093c12a823503be224c6c28d4b1ae2351e6a38d951b0217e47428d910eca4b843a58d750c6a49cc4428d890c1e11446c686a71af9351e2fc87410c6a18cc93985cd1b1235d46a284511b0235f495686a71af218446c64d458eca1d8c0ef83bf0bda1712697c5d1078f134c1e34d2d8bee17e46ab4ce99bbe11446ea4cd39c0611446f64ccb8b9a172c6e5493180ea012412780b2916b1dccaf048b38c0e184c12d471b89ee180438d486980da13fc1f748178c0e1adc32e428986e20a223f5c52b0ab23d323cac68d11411bbe2b58f188b4b19842d286090cb91bae1a283a48a173ff427c85a10a6e00ee37788b310d100be37487530eaa142c11a802f00761bac12a8253205e413c8228fbd0baa134c8d546eb8eaa00bc72a45d78fd61bac735403b8eaa00bc8388755005e100c01d850f126100ee3aa850b213610842eb803b04aa39422ebc7550b3f1d4c85a403b8e6e1d54374850b2136134c11a88c305de15fc7bf402f8a161d5401d8795005e426c8478403081a175c287859e8baf395c12990368b3f167c1298d6b19b9167e2138e3b2502334a017c03b0a1608d420186e903561d4c3aa802f1cae012c12a92bd0b3e4f6489884cb0e6e15fc0ce8f9c8b3f1d5484d803b0eaa00bc72b840d116900be3ca803b0a161d4c3aa85d7005e167c6fd8e0b1a8a109c12a8cca8b3f1d5484d87550076167c213908e8b3f1e5466e8e528aff0c541aa88170afe45b42cf45d7a27a44c470d842719ba39f2017c6e90eaa00ec3ca84030a1e33a418a850b046a06ac39b82ef0bae00bc95e84cb06aa15fe40c8817116645b42bf4ce99f3a3e94696842719ba38c2017c02f26751e5601d83bf08061ba40d587530c121d541b387630eca383470e8dfd0b8a109c20681df03c255846668de91a8e35b496a850f05de1c94697831512dd00ee1df81ab0c121d54229803b08de38d43ca836f06ce1d8c1bc876519d211b42e28e1903be078422882a31a8e35b41668e1505060ab44a147958eaa365c3ca4ea580aa012c0d04795880600ec7528cd30f293a9601d8cdd0806143c9404e3588a61d54754479588d6143c0d587530c124af4228844f09c6457c3e1801f08da1e5201dc4530eaa3aa428587551c6a407c752850b04aa1d54755803b1fa53aae752850b0eaa1d4c37482351d5642d439b958126753aae285825511853a9672987551d4938d61298eaa8a171d542858e3500aa012c20194011d573944752d081082a426a72bce571d4a445420891269d4b1054213910e9caf39e4738840d1cd507ae0f5910f21ee106488a4e3588061d5471a93cf126138d62858e570806012401787551c6a24c274dc2ed05de3d1a498d09b1262420271ac6e90ea61d5439b850f216a407c7e98f7f062a38d272bc7551cab394c838842121351bae87b84212229142e3aa909b0806142c72984270dd5394e3aa8e508fd71fac73c840b22011fae20384151cc5142e3aa87eb0a16426c498c40720e107ae0f59101080a449a0f5c3e5081a07aa285c7550a1642040978fea8a171d548408feb03561fac09586090806197425592d50a164eec35984648fd706ac2018753257a158c3f5893125aa067c8af4e35846e4cea498c755210124ae4968931067a24aa45ad0811b2e366466e48a3846e407a3f5c7552136100c20686ea8f2b158c39e915f0a96154425f942f0ce20dc41b583330e691bae3758755211d1bae0d58609093a1972374c75520c519de8d983c68b3b106420690f683d743f4203910e835707ac0d5457f8dde168496741f38bbe1d540f991010eaa07cc73c87550c9616940f990dd03d619342f08753006e102c39b9003227a4cec1888e5683e707ac2d2864d0bbe178432585c70ea61d5439b81f30afe39f471a8e590086134c177921f262d15fe3aa87530b8e192c2f085df0c9a16940f58e6303e710542108ff1220a430439b803505de07c499d87e70fd60c448b688b50dd6168487b850f236240bc9678f8683d71d5483181f30b4a15fc2ef85db0bc21d4c3aa909b0b3a07ac5c48d8717e20cfc60e872518b2147c62994551c660bbc72641eb8bc2177c2d287550afe07cc84d859d03d61e545f881e9067e3f0460e84070e4a4b547e141eb8bbe17843a98e330cee07aa2cec24308423f020f9c5a50bc21d5437481f320c60d241a18b7116f653643928b9d1ca62e8a0f9c5a50c9a177c2ed85e10eaa0a7c45181f3276e414482b8cf3080e414a0f9c5db0ea617846c386e90b4a177c2e387550e6e0d241a18be30e4a301c7e990b520e2426c12184d3080e07cc2918e510b3a1faa451d0712136106484747958bc2) (q (ReplayFast.packedGroup 6 0x21a233ac623046219d420b88908ceb30c465a46238462026c02486232c1e489c33a8d6d1bb9188e31180710a9a008411887650ec6077c33a89bd1bba17843d385c4937b188c03982311a3a01d46ab807119ca0274173809b0a9a0dbc1ba8d2d137a070c11f83150666286454280e523322bfc24386250d322c8233ac62306de01cc03a809b06ea19d420989bd0666357c6918315047e2c924dec2311bbd19d631180710a9a08c433a8d850f4f181c24346758c4600843b2876303be35142e285e11b8a101c70046238136012420180b30266100c04d8049016608c41bc83670a8e15443108fff244e4c7406c93511b52119c33086730c4619d46ea84131be119d6212840d1bb9188e6ec8e01081e334a310c6210c4637642028dec8c4710642038dd48c4336e46de840d1b8108c620182311bf6026cb52849f1c320942118c2510f4e10a421586210c4608c412482411b82077c2f68e3b1a9d188e6e08cdf0a9a0f040ef85470eca0dec2f691f91c1108c604d81df1b823ffc2f68d4504fe38ec2f886110c4638146a285f1046218bc5d9423181363ffc13f8895112608c48b68fe7137a19943518674937b35f42288ce68c4733146b286650d4656a431746218f4e0f04201876506f615342a381df0b8e188c2e486211c7647e46628dc101360dbc1ba9227263a26f437e83351b4e382418b8b229bf71e9c65882131982387c65c809b133f3ffc1bc836708a2114c15047a784a2107c6c042519b0a084e0ef85e119c5026e109809b04a21e9c74286191a8a37ec70d899f1981386e211841f197937ee6588dc5085637023d3c7a71af239546fd8e1b0136094411a81df1c76179c2f58d851d6a362473e8d7c9d6b00dc755cd711b221d1c31a8d812536225273ec6a31caf11b46c64e1788da385a72acd750f4e026c0ef8e549bf7386c04d8251046a077c6fd8e571d0a186471d8d450b8e36143548631112a46cc73e8d749d0b1e9c6bc4e7d806e46d272ac5ed1ca9395e72b85e71b11395e3d3809b03be39566bc8e3b8eca1d8c1e096fe9bf71e9c04d82510eca1d8c0ef85f11a8a37ec71d8ddd1c1e0f042f385c49c7717c46a28dfb0bea1e9c3b2837b0a9a151c0ef8d791b2a36241e085e723f137ee24485470ce611823d3c2130f4e32a2612c4f723891e9e04d82511b0a026c11a87650ec617dc20b87a7077e17b46a292190c2e35c46fd8c250e961d047044c25a4e618d445c8bb39b1211446be48b98d4e36323d3ce3b1aea36442e6803700c608d43b185eb176622e43d3873723661c042658c249ca71d8c30b83310e6938ee20b85f700c608d471d91f71b3938ee11a84170bee018c685926f1c7538d63b18e349c7717dc7428da69c6b185c3954e318ec63ad2715ccb91c3f109465e4e139b961d146e04c258b9a108c9474c1f88da37224dec5c90b96384c2288df48137084c12f8e1b1ae215341b783750aa2077c2f08ce30136190431e86090c860cd44de851106ce0dbc70e83b3184a38ac60f870f1c3d38ae1a28c571c3d30966128c6b0e32387a70ec779199b07443bd49bd83be17846718d79082a10447068779131f165c6f647f5999a37a204dc1df0bc2338c70d8d710136084c3b287631a8a17144c78db9006e351c11a87630fea38c43aa8de88feb355c6f292230fea1eb4974498f8a9a0dbc1ba85511c56102c4de83351b2a387432b898f0e3214444e04e1d9c3a15342a887190e2214444f44e1d86ea0dbc19a854d0aa214444c949bd9c56102c2a385511c6a1d543a9865709ce26f470684d31c3938d63b18e318e56061c3964e2b846a1d8c6a986051c563734718872b0e5a13cc1888d47250e49e48944e318eaa3742715cd53046a488c3fa884d2472370270dc2131951338e3b287630782338a6fdc41700c6480a6b4c3c123f1358e3a587471c0d2d6e02b8b5a9ab7182c12f4d2b8856357a673c46f19cd33166ad8d5308a2358a619c6111a8a37ea618c41319792ed62368cc49767108c92f499f88423802317c5c90d4618ba448c42b1bb121a670084171979026e1ba836f0666084c11a854d0aa2077c12f85e11866267c2f886410c7a181c305851b013633246d98d691a5637944488e08813738ac1b78375066635c46bc837906de0b1404d8d0d1aca0c6427f8bb30d1a30c204dc09b0fea21344348d1097672ed43878bb2999b37442058ccc933f077c1ba836f0666084c12f85e118661d943b18d451c3617124c9c9930e1e267a70dc3c106ea0dbc19982351a8e386c32b8e35195a353c68a8da71b4238c46ce4e358a9a15441e0851b1c6a34346ab8d5f1ad213dc18c89929c6b0f046a3854d0aa2146c71a8d2b1a464ab468e4e3587820c544c9899f0e1e33246f28dcd1c1238c601b92049c3715342a883c10a360dd41b78333131e27046cbc7191b6635a418a8d2a9a8f351c65e8dd9081637026a3cd47196210546dc4d47880e108465a4c338eca1d8c2a686090e6a4f7c2e242138426351c6198d970c2a35146fe4e159c2a370420d8dec9bfb360420f8d749b2f365c6bc4ddf9b4e104c6d04c33833a351c109824f04aa08d46fe854d0aa2146c696837506de0ccc2018d6d1b2e376498e8da11aae34746f28ddf062a13ec45e8c3319fa13943ae4dfd849e06746a38213009208d40ef8dfd1c3335f42128d809c2b107c2128dbc9bfb) (ReplayFast.packedGroup 6 0x154418486fd1b0a182433085110d06058c6d68d031c061d0c33a4869995221a40038d45114e18646bc48a790d2229c1288d78914f21a46bc80071a8a17b41df82310eca0dec2a6854703be47e430888b91ae2352c03093091b2921a61f284890eca001c1df87630bda085465488690426001c6a285f1013608c46c489cd19a200c44538eeb2411229e3038d8d2aba504a434c213013604746c489cd19a1084e1098ca90136001c7ff867306f20d9c1508489114e21a40038d450136489c02b83bf0a9a0dd42a881df09021a7403881270176044c76a969d292a051a453c09b000e3ffc339837906ce0a841e388698136001c7ff843101b25a92285c5130e5d0a9611f92ac842719cc2858489000e351415282130c221b22152c007091235141528007091217b41df876303be4c54364450b810e12240038d4510d2094449a88a70892142a49ac6a51b0a181c6c648a78c0e0f1a434c0870912001c6a2861d0d52142c35fc3f30891142e118809b2ad22ce21e3c4892de1001e00384890d7d00f60ce8146800f142c1098d85000e0f1c01e8db91866372201ec3c70d7e00f42858869176900f601e850b800e35e201ec3c1078e1afc01e82310eca1d8c0ef850b0be217142f588a691c31d143a58dae914f18740439569006e39f4755450b8c3a021cab4803d0b9208c428591b3112a39f4318450b87821d943b181df1b1a3604308925d0b8a17ac6c843c78d7e00f42e4861d04621a8c2f983c711c235d46548d712ad200dc45386312366226c3d68d81178621cc9748d910136077c2f593230a15229e2f986a30cca1724118809b112a229c31892fb0492353c95792f291c30f1c01e80071b7232d401b85f30d4608c46d0824911c24b7a1e3c03d0b92001c118809b10d236e46ec8da10e9633bc44a91b310e633f499183c71bc521a604d88688a1738ec678403d800e35e41098d8508da026c1bc836f007a142c04d8d4b048232a4434c43502665a9201ecd75007a17341e082310eca0dec2a6854703be36346c485f30bce18cc8fc873b99be365201ec231013622548d98d89139a334401e8da48cef0de41b7850ba3964bca003c0070d7d0a9630396f0842b4864b7841639c1e18dc854400b8ca250da003c23101363604003873b0bee002c99182150e6e058c8d082a5112647042668ceb0a16341c8e990eb19e1142e2fb8c2482c7002c2f587631b02026c991873b0bee001c1f282310eca15342a881df19f636740b185131a3201b427c84cd133224f44258d530b8a1f2c30b92a7063237320b1c00b0bd6360404d932303be08c40b1800719f606741f284471962018c96c87a52382142c91c8dcc80171cec2fb80071b02058c1f282310136332c0058e131b9618cc44991c1099a346433b84d719f6066c2238b3c8cef372c2a8854709ce08c404d836706ea2ccc223819b19f621a46ce400b8e76001c6c08d0b0bee08c400584d309aa36bc6638d050e96066c8d08d2711264704266400b8e76332c6c085510a8e139c2fb800702c60f94118809b1666111c005819b0cee36bc8a38d048cef223433b8894801717dc1f2854d0aa2144c59f84f91a2a1d2c0058fba8e77001c6c0816307ca08c404d854d0a8e15446e2873b09ce38442698b33088e24d40cd85131a4a13e459f49359b5638441b383751a0221a618482f116211cee0b18dc5000e36041f2823101364c8c10a8b5f1a021354599873b088d08562f58868800f058cab4809b042a4c8c6ba8cf50462026c0b18d810092085499185eb10d24b14173873b10e620e48e0883f0f8a4b3400392dc8e771cdc6e28d0109aa067469284f91ffa166c8d2467589ee4674a1442159b02058c11882151b8a38446978dab0e92175427c91a5033e340210acd91042a19d46c082310bee1d1439d87f5847e35c239dcd5309a63ff233ac215033a343411f8d14842b15442a384e70cea058c3ae82151b2919d604d855107ca15346c091d30a261cec6ba84d30ce91cee04d91d31a2119d627c8c7c8a1747043b28763126a171430b90eb1aa5058e3fa85e10a16058c43482158aa2151c273854d07ca1c342888d751b0219d46c841638a9a0f942a8870d0a22178404d87650ec6151c0ef863f0b8a085401380192c1e058c6ba8d8109ee273c26a84d319ea4c8c6c8450b8fea1cec2f0823101361d943b1854703be26f431f85c5042a009c00c960f02c635d41738737010e36543a9850b23a636046c8955d1271142e6c08d911a221754269850a937b35d42a885470bc221a4273809b0eca1d8c0ef8d950c12171432d86c31b02364426989d90e92418a448c23d244521a604d876326462d7c38047f58e761fd404d85e10c46021c118837906de21a476782c52aba2ce43468b0090d31b0c6cc47f5813617843118d8c8e7732a4099809b195210fcb51854d07ca026c2f08623090d19d6269873b09ee31ea311c60724c508c63118231080619d498e8d468d7f026c2a38463139a118233ac6bf0cea026c02981612c1d1afe33a84030136224433086bf0fea114c31182311af221a465c840d197921a620884151bd91fd633a809b0806224433086bf139a188c118854708c21b0c3fa46bf8136151c4348fff08c61afc23448918c4608c404d8891244e351a448c5470aa23b42434c37906ce35ca33ac6750c4608c46608ddd082a)))) (q (q (ReplayFast.packedGroup 6 0x240e2ad890292734f0440643c3800a272c1e18349075a20b43e8914302925732281c16d0a05240e1c286ee91f323e4481848d138523e6248848b11f1246643183a891f724349e5895e91bb0d141d648abaae20cca277c56309dd229e003925691030e7499f485f87820f0c3dc44db901a217c26d48538d12037c9df47fb89fe3e8a3dcc5792d111e2e16c86ab872a0cca336d1af0b15199e1a483ac8b27001433383c1077e161c2c484890b26110a334c3430749164ea8583c1077e12242c988fa8ccf2704a8596a088e3059c2c642179376085c4f0852b140214744f88569078222a44d280051396267c4a08343070a0e9441588cd0ed61c344eb4217877e085c50082fd8dfa4d5210bc3c1077e14944f8816105fa06040c38167124e26941c2858d22ae1baa013cee90b0500660e7821708e212dc00c83bf004e1584230942b08c5163e12a82088a3f07240894217899e12842ba83c10902037c10b85bd0b6e1a7c08881d1124e26ec2b8838522b5133e00289ca88e3001423881d1135111c624d83c10aea120406f8005070a072448c857122b507ae3848760805719b483a40218ae6144a002c1eb004200ac28f8005077e0f0c0cf91c680570f041e1802b02750fde1cb920082670e5c8ca413191561ee40774021877e2ecc267858f000a04cc1298bb3046a415c80980210fce45b4943819d2ce900861df858f000a04cc83482551f8e00848498235199e07bc13f8e9f0262579a099c6672121008622c849d08aa19cc04a83c30cd21554010847121290086002813308aa0f0c33980950cce19a42aa85750aee15ec01090908057067400240218b1e001400c84030f1a09540108689176608d42de85af00561a1c35583f7053649440cb819f0cda59ca355c38f03a519a62de85af06ce0de4003829b0d0d199e5d983bf0ccd163e1e09075077e163c8488667881241a22c7c3bf099e100c2d785b70cba00640108005096a02ca267d083080a41a2002c4cf000a163c2058b4c8b1f0f0483a84cf877e0f0400283b50b1e100c2db85af099e19642eb802f2632275c5e144cf877e0f0400284cf076a1b0c2eb43b5ab7a1054215842121e9001626780050cd21b0c33383b48cd30efc1e085d68ccf0f041df8b3709b3101c2098e60899f229c4c743b587820efcb4a4005880616dc1e083bf000a0ed4b738b3f1ce50ed61e083bf000a16dc2018939080e107c59f8e68800b163c00284f317860ed44de89e0876b0efc1e085d71cea24e426c8e29080616bc2db83bf07825b9c7398659000a1d541e08e671cee13fc0cc8e2e800b274c73a89bd176a273c49c84cf0b1e278c2ac89e511ba16bc2db8403077e0f04b738e730cb217544c784891cce0ed42b4802f0f1639dc43d88810c021b44412879d000a19a433386aa800b222c42988470ff600141f74bb593a60efc1e096e71ce616bc2db84030cb20f041e1857717692f0e4de851e976b00bc28849d3878224e42038e408a3f4cbc4f1851f13a52cfe98c85d693af0f041e18fec92730efc71f458f877e0f046a38939114e275c2038415195e163a59bce5b083e39a24ebc939114e0efc1e08d4713ae32cc2c749d79272229c1df83c11a8e4fc42c74939877e0f046a38939131e163e1e1858e931f0f041df898f1cbe399c2028e6c931f0f041df8b3707820efc87c840b220d24e61e083bf27e232ea45cc3c1077e194405684468c4315acb8045938ca2110210bc575281907ae45c83c1077e164c0f582170912165c4eb84071bcd164e45c83c1077e18842448597131e101c6f441eb87820efc1e1893903d6163e2c9858f0aa922e61e083bf078622e424481eb0b2a164431082170aa9229e45383c1077e2cfa5d9c3c120e92d361df9068967f2cec72d840d1cb92cee20c84071cc92cde20e841121e5229e21088a6966707343bf4b2183b607743c749d9871a22d24ebcdeb0b2e382a4c7c98f1c1923b61e083bf11d926f62b195ee933f0f041df86570162111a45cc99f0b2e164c45c499f877e43f46de8dbb127123b625288ec82030f042bd810109012666058865a927316442ca917a91f724e447d89e4927314744eb88fb892202b447d4935939e14944ec48ed815a110a45cc3bf1b9e37442c7917a914f0f041df8427082a43c2434c4af286d0f3e26c83ce8feb0114a20466da13213fc7b9462b8cd619b416443f78806176c304802f0cb1024608b809085fb12f417e935a878f1d1c58b42318e8e4cea10ac215169e324c3148c70842b08545a68625166d0856313862b18dd084e30a888482c7015c003924d27d1001e0b180071af9063e390851081373ff468a40078136267c0034163800e35140b186150912183cb784163842a058c30e80071a8a026c91382310a9a154440e818f04261cec5a48b3b07ee1442109c00702c63514109848911da09463fa8d4a8427058c0038d450462184430982131b01063e0038d4504a2063c6c642518c220a920c7c2510d1221a4244809b000e10c4b52812b031d094634483c6842b21a424480070bda0efc3b287630a32085412842a59af2365427b8d8084a3122400385ed10d21464b788d81000e17b443485191a8a183c0b18231042735e46b88d4b054a36520b1c869000e058c21e8d8482c7094410980071a8a026c9138fff04624c746bc816109960b9c1b3854d06ea) (q (ReplayFast.packedGroup 6 0x15443a8850b9c62142a4f0c36f06ea0ccc58e854d0aa214546cb8b3493970a94003861d04b2094459e8007054a187412c82511ada385403b8cab000e0dd41b3830713322c624e0c7630a8e154438187050bd213a24cfc2450476353a49ecda705de381a495cde305de368242fd2b7257917061ba836f066a369c6af85c11c1121666648007194232b41b78375194a0cd42e0c23727ed0a966c285c10ec6366442f89a50a8e154442c82a50bbe139c6c08d91130632a46ba84d308422fca152c7630eca24f43aa885f06de0dd415281e10b720cd432e877303c235c4aae892a854b00143b18765127a1d5442f89a50a9a154467185c50a2218344c182a52aba2c4a49ec0052d5a24f242ccd9910b2267c3248e1c933f15443b1885f134a151c42c85df09ce19843618d811b2235f44c18d751952134c2138bf290b3001400387650ec6216242fc005000e1d943b1836706ea0c1cb6c875710b3216467185c50c1a217c12b866090bf18f442f48598b7221624c4c5510a9a14541ba836f066e35c468889891b01260e0038d711a6e0bbc6c845c19b0a3664003876306ce0dbc1ba819d033e0c144c18045025e1e3419985c1133e26644d2c7572bed267e2a8854d0a2a001c1ba8367060a35c46c0836f06ea0ccc68889899b2a0c6427d8bde9307001c1b38d990eca0de42a38551053626244c14999800e266469c8d4105e233b24ccd1ff05de0bcc67c49898bb625024c1c46908ce177c02592bd0d86165cac184ea92db001c69b8cd1050636224afc12b25cd255e3068253252d250635e8686927b19049684935800e350c1768d068b831d542e0492780c6105475849218b2e1df248dd1ed074d24367158429085637b247dcd851afa103c6bc48eda4d61b2245cc00706f20d9c14d845f1325217e33086b70d865bc23fec6090e551d9e2f48e3a8b831d8ca9f45bd96162c341a28b168b6f16a439545af870a156c8a4456589223c62267c00505420a7405d91d4878700141cd827105b245d4a4081a71dde322401696870ff90f061b88363060907ce330860903e619721dfc00501a25aea10bc0050bce251200cc00511ee0f2a005c6d327090016267800512da085c00585bd0b6e16bc1e085c10aca128caa6848308fe5bc406f854f0ece23b4b23801928424d3c8aa895f0e1e20ac1e18957075645d41c0898280331d9c005856509465534002801913f2085c49083bf176a14946eb47678782002c2b284a30906037caa689e1000a25b410b891b13d224f41a78fae8b270d3c1d64565842e00642b288fb094a074a1dfc005042e0efa2b2c00513310efe490870f1235001600c89f912da15a400583c1077e00143e7887b0ab60e140d78589018612247ad4005800a25b400c89f90ad20f048aa88cd2d1e1c342b2858d02ce145c2ad83850b26270427d90308b2700644fc83c1119a5a3c38691550aca16340b385170b26006410b88fb1172074a2c9c01911f60f043bf89f109f613fc88a4565842e249a1e1d5ab12d9085e3b383c312da085c2c983bf1402243417e893513120d244a043c392da0e142ad82170aca21ec44388cd0f422694b4793a1073a05fc38693031311085e10b885f13e1085e2c9800512da149447d8a011396085c4cf89890786250249ac99f099d164e4b681c913f2156c42f8569184a24d44fd8592984b07244fc855b12da2cfe7a689fb910e26ee3d08d5c92db23ec4dd456580160f042c3858b0aca522a486c55b2cda3d32013c48b004e4de247dc1cd121a071c61288fb003227e44b6839704e2156c4fd8491167d25b64b68c2513f600644fc8491186f156c3ca4c338ad24de2618c4910f29309661981cd186230942de85b70b5e0f042e081c72c8e2804493890d12da03949a7956b1d5d30ce6128bb5003227e447d800b07820e5c914827101be071c5008927167e4d3c244870f08fe15dc4f84c31839a23ec1c795e1038e16f42db85af0b8230c2612c5bd0b6e16bc2e081cd0ee6071c6128c31921a25b4b2394e5124d309647d8bc3871e57825dac0190ab627e25d9c027268526969a189a4848f526c11c8247209921a67e48e47048641622b7d5b110f905c60b88869046e15ba5a6c7730ca21d7a49ac9350a5614744f449e38a4a4f2247dc1cd13c6122400c89f9038e249c2b5855b278a23ea59fc9270ad62cdeaa791da93cb040c16349e3839a002c1df83c12bce3d6a4f0c3c1077e1954b4d49d38206120a4e7c5692791264e1bc89ce92bf274c4c9871913d123e661b8fc490d3402c11d90588017002c3b3c01913f116762b487668017002c080c6891385002e1df84890b3a118498f846500164aac00580c30aae1224344810112bd002e2ab848911f21a2448689e1091a272c479852b001628022cec55b11f21acc35a868907820efc479859d10d2272a4afc927272623444af87d101ad275e09483ca93a71c444c949cf800e0a724ded3b5220523e600c89f90ab623e4244801913f226a634488a093330f041df899891f31a242de85b70d3e26f447c800513960f0400c83bf088602b40e948f9839a00644fc89a911f2270e2ad88a093530f041df89a9088526f61e0857b022212024d4c19d1fee27ec486801913f212444d4855b1be6249a4d4c5bd0b5e0efcaf3868708c9266622185b70b5e0f041df89990881263e19e8381290d) (ReplayFast.packedGroup 6 0x344a273c00526f50f9e0029320832300140c843cd800a47221a9c00527c1035600280d4854b0014912422b800a4862108c0050b8900b6002802c825b04b4a4941ef80ee10c42008b030a3106ee024858e813715a48ef4043809a4c6a01ac2a50eca00d40f0804301361cec470821306a5026e0dd82351b02010c0f78035054a1874108809b0eba4f3c11a854d079a3a0c240956900ea08aa1e6c2350a9a121c23f807b2a86040c80095688137001411a81e10c3a001c3b2876306ce15341ba85e9261a38ec90c85c5060a17c438484cb013601fc23f95690457012c53a409b800e15342a385510136091469d8ffd1a11026e04d8da0842307bc63c41f19d860cdc11541bb808600d40f081bb1c7617a4003837506ce0c1c0f78bfb03c238ec2f48982837700146c0804303de00d40f082a50c3a001c3b287630a9a151c2a8835303e234ec2fb821103760b9c1e686170b8a22142e389992476224c8e084cd225234240cd8ca0879b1544003854d0a8e34ec10887630a2231ac3ae85e90e12132c41d8536837700d46c081f10aa2001c2a685471a7608441528353008607bc30e836706ea0f34386851118d62fd40dd875c879b001401a8d8103e21544003854d0a8e34ec10882a506a607bc0f087650ec6350c30b85c50b8e0f9a108c00709e613dc27c8d431ca634220f8c005054a00d41a9804303de078400387650ec60d9c2a683750aa2173c10885e9261a171418285f10c2e18cc28888950fd20f345878bf503e2088c01f8bdd0e32341a1e6c005054a173c01a835303de1d8c3b281e1008608442f485c5261a185c6c083cd09ce13dc1f344e79b420bb467e43cd926a36ca108c2a50b9e00d41a98d8103de084449589990bee48ec449889b23821eb426683cd033234521e6c2ef254a349c0cd8cc68423001c1ba8367060e07bc5fd40439b0207bc01a82a51b32010c15185cf06a608446ce8db9048a17dc91d88951126226c3f491c10f5a469c26692a519f634640cd8cb0842308446b843538ec615342a88737118e1cea108c5cf0ec615342a8874b048a4ce41a984e71a16378c10883cc89cf173c65a923b042222521e6c89523e637943a888c686a70914938819f19e90a8e0038d368087001c69b8d7103de0a9430e8007048a010c1308b3c80870a94122803503c238ec2e381ef1aea010c15181f10fda3e048eb42a3854a09140f7803503c238ec1518d7524e2486c6cc82e706a6067c6824353808609143a584f30b8e0d4c38284cb079a20fc8d991e9112a14c431a857d0d421de21a9c7510aa2153467b42a3800e0d9c2a383750aa21b841779339060e139c5f984d7033e33ea0f7c2a51bfa366415280351b02104c6bc842503de395c6be41ef83c238ec2f28d890be610942158d7105461b84470800706a6243465082450c5e22543f481ef08a6326a1a9cd7105461b8447083531af90a8e0f082a31b4e377c6d7841f1c7617a46ce42a383c236042098425083e142c15185c10cee38ec6748d6c8cef17a42f18dc68b8337d46b58dca8a17107c212841303c2142c71d85c10bd2385c6fa45c1983e3852285c0050eca1d8c6b68de31bc217a490c42a39b021d2c20980070be60a8c6b68de31a7a4c341228cfd0c5e3e548d342a39b021d2c212850b0546078471d83531bea17a470a4353800e0de490d86190be618741b78677239608d4aa8862f11323b5c0cf835306de0dd42cb940b0ef10d4e003837506ce0c14188823506de17041d18e2506a627044cc45c186de0dd4a0589208a17078421584170846381c6ec87671b810a8e0f08cbd198e104c20f8cb50ece32c201ac2a50c3a001c1bc836706ea0944285825d11f624342e087e7006a24f46508cbd198e107c658930d08a2114c1828c9d1986326c1518858927b001c1bc83670a9a151c1ba85510856108c69f8e071b824c342288453060a33fc70182a319aa2166176828315dd1f9e6d3842b195917066958ca4806b001c1ba83670dc20c1c30e825d04a20dbc01a8ca1197a0bbc2098859196a143c1998c9f062a2c2a01ac00706ea0d9c370830704a210ac20b8d3f1bb200d449e93170b821f9c287916d137e348a47dc2a504a21874003850b04ba2cf2470cd6311c2369a45cc0452469217e42f899f1a71217e0038245047e34ca285c19d000e0a9430e825904a22cf442f8d99054a22e4285877106de0dd419980070c3a09641288367033e0c146b88d811a9633d46888b1f0a4622f62fc88bc8a170dbc1ba8333000e187412c82510a9a15443be850b0b2e1cec28a89e116462d2438c8e09084a37e245cc2a510be1a846cc83a30ee606740e380070c3a0964128854d06de0dd42a883330a161cec28a8b29151e505c591450b8a9a1544285485f854a18746cc800706ce0dbc1ba825104b2067419989cb10be27844f4830713062c3a42fc04b06de0dd40ce8333000e187412c82510a9a154445c89e910be144c03b80b3039e2cca42fc37500960dbc19987630a8e154439a85a910bd22e630e800706ce0dd439d88b9060e1d744c18b16917315442a68515009622e430e80070eca0d9c2a38375261a5724182814713e2377c4fc896d08a623ea4fccaf115ee2bbc38c893493e301dc20080b30b72127c1df846693970dbc1ba8d99054a067419980070c3a096412889cb13d237f44f049e98a9a))) (q (ReplayFast.packedGroup 6 0xa0c1b38cb583ca077c18281612ac932c638889a092530a0c22cc45910bf566c49f445983c2077c42f8d848507256c494828303c6007c0f2837d12820f2a141c3b1125211644a08ea903be0a0c7e94941802e009409780dc925311644a096ad03c2077c658959d125132c6b568017004a24fc65a8cb1039a037265ac1e103be0a0c65a48e391c638ca658c1e103be3a5c71082391d1525060f181e507620df40e68cb08b1f27f44c286e713b9116604a918b08b2163a355cfcf203608e472646878eaa0cd22dfc5bf0b6207840ef81711282416a2c7c38d0b1e0ec43438cb9039a077c473819d03d21aac4758cbd867e3f8a65cc38d0b1e1a1c0ef81e1039a239c0f48cb59c6632ce7df88e3847a3eb2441cfbf1c7a08e48054687839a23a22c7c6870b1e02ac484468783c2077c12b858f839a238a22cc095231616fc2d88cb30d0e12746598017004a045406e81e103be163cb5684591d163a5c74c8237127d1166b5681e103be116447c811d1c7a38cc11b8e368b1f16fc2d886870b1e045400b801f0166009406e838d0b6207840f185c30762067c0e3902d0e124dbc4418cb5280e55d2441c1e103c6077c06f8cb90586220a2c7c5bf0b621a1c00b8025022a03741c6801f0b86077cacd858f1282194c38181c7033e044c65a8883197332e47e2963f20a932e697a81192c7e3a6265ac017004a045406e8e811de6072a659c3b1215532c600b801f004a03741e542bb83c607941c782bb2d1a0df2657c38f0d060aea656c5732cb532ae8618486995316e42d881e103be05c47df900b0cba08e40568e3c994f02acb5649438aea250a652c33d0759327e0e88985136e07244918381193b0eac4e5882a9937072446f4b3b8ee246fa355c1e103ca1aaa544c035221525b62ba8d5492871dc46aa49358ca6566a499c33f0692262a488c18709e123de2dc81e10b861cac19c471585da1c548d34883922603944b0462f8eaa196a2c7c1e103c6566c35982c48a9b1c340f081e51b4624440c3922f0452250a29bc35f066511660648928839703244aa4109814e07dc12b404382123bbc0218397290209c41c683731912163c1d981cb06120c140fa93350a9a569c49981df078642246c98ca308b113662a785530a211166844854f0aa6068c22c8a850e32144454444598d12153c2a9924502ce146c5a5941d16490a661648537058504260848397008645cc1c6918b04e20a648a88201009e24d214cc109072e09c41c694390086072ca4082990616178c06980db08be116433e88f70b1e18bcad389330a6e181c459844502e20ed459e4109808645d41cb917304e20e348bf829b03fe136448681091d3918068d8813289b30e34138829b072e010c95885e72872462c3f6922900f604ca0e5c27100860e341cb81cb28ce3bbc1be41cb80860e5ca408271071a0ecc026858f0396454410081f505f60c0c1be854d1266136440b86b7080647c439b8755033235bc6bb8d931b1e343c30086d10632220a26cc39704e2072c8a8838d00860bec1be854d1266569c0fa84d908a6111c6e18ca3167924ce03e80830585136613881cb22a20e341cb804305f60df42a6854908c2569c100804d0892058495e41cb8d0a072a1dac3b512662cec26c8e5a90d321a4272824529e11396719822b84923efa0e5c397008619cc04a9173071a462c026893480870e5c1c683b306ea1d8c1bc8007006a0c1c182804313260a6c2f181cb0e02117c3ab84592c0d072e1c68375000e0c141cb837900860a6c64483071326178c1d980350eca1d8c37e84e502b6163c64d822b0ef2072c2cb850b2a7a248a285c21113f6181c220404383a20e341ba8007060a0c1c3b283790ec6151c1cb83b312da010c16482c30456142c2f486fb08c21aec3bc496d86ea0e340038307060a1d941cb83b3193a1de4ac195c90df625b464f8ca1800e1d943b182592b36087c1084c9f95fa067cab44c9d872e0e341d98773071a0dd40038305060e00d43b1819f02c21c04b6c85e328b655a44b68afc9937001c1bc899305361ad42c74c938aee554a638d46f286931be7948eff09f23c92612c49f08cd307e2918bf5891a162a5f9d51709062f7e0b3868924892f762ee91ba831713140c58514976b45ac9bb4b498ad650d2145c0c905164f2a347c3f10275085e13882c32312085c14d413182621a3a59ac3852a0a0eb2599c16722aa1632594c3d11845136e2ae815309b50a46148829706f92c8e18c831520392c4e7be83171eb92c3e05480a100592c2e932924295ef103c249920b25b9001605d804d00092bc67ff933d08c92bbea1d93b894eb09c48ca835f0539280630392fc93f719ac308821093f346b4270870881230174018809093e3047c8a281ae93d315642c349e18ca61b324e5c571133f455446694210eda037c3449206928b0dd41b38007060a1c2249ec17903060efa441c88309fe4a52002c00522c124d60028e7e92570014a184921800a5612486c005294d23ee002969c91ef0014a2648e1800a57d20c4c0050311231e0029494910b0014b104859800a588a41dc0052b691fb600295c08fcf00146534767800a4c5239dc0052add19de00292d68c670014a324105800a0412317c0052895173e0028f508b8b0014a2f45c1800a4caa2c7c0051b15153600288f68a6f00144a2450b800a) (q (ReplayFast.packedGroup 6 0x504a5286990aee19ec39285d703a61dcc6fb467b853232840a094a50d3212f42bb92670a22580c55f88bb0cf633c4a22837106c633d613c960d0b9e2384322875c99e30dbc1bc94449943157c4a145d7897a46c40c7943c8533529434c81e12b860b1c1cb810303be536464f81d282831a6432994a502824c1436384a709565b120a0c65302821a6438e85d725fe1b043b084a70e42529434c87510bc61b342e28299095619ee1cb81d28baf194c0a0870d294a1a642bb80df0cf654d43b08cd10d9a19cc65084a308de0254270935b033a175c9a78ad48cf71dc43b981032981050632986990aee499c6788765202219ec13c8673012a1d7c3ae881d0ee61b044698393090a086c15e814106f933c649a84bd0aee14441fd865311c21d7255fd1b1157d33be366866b0d9d33b612f804904b133ae196832906f933a609c80650f09030603280b70181339e16f939c99cb020c5454cdf8c162c0c1a84cd59606486a38fc71f05c20cda669c4bf221533460d59590805f1d6c0178760999700dc210924a99930a54147832e998f04e418c8172998b069406a8eee99870a7c660d22708c932d61a5891899630e142ad8ea0994f0e049964c9b8e4a580a5dad39316731a244ca483b873620ea591c56327dd25163b189448523001c1484b138ad24d8a1e7c041079d0a261b4828896170e6cb2c491d800e2472577c00725ed2a2e003925a93db1accb29418b8af2062a3c8c3950f2117161b585c4837717840dd499386ce264a4f3c67d27e920eeae1883a93bb0574b7549218ece24824cec3732d95265e2ed95248b8b0de42e247ef893e2c0c7ea81a7034a0ff41df802d07be1fba4cac49f25fd262e2468491167125ee25e868e92cf15dcaec4963906220aa4aac4c109d1246648c858692a70364a79408b85a2022a15dc2bb0505253e1c2856b12060eac08c9158928f156cb704941870a054c784493380520232496c491124715a49e3491f8aba054c1a58b34922b156c8a54905926625cc1a1896e920307840ef8e8b1d2e08dc74c48fd87e22c2a47bc68d248923d60f281df07220c12474c4fb24f5239e2918cd691bf07840f28da2874b23a446f88e70ae60e144fe898506960e94415882d0fa220344ee84bd0392488449148df91d2239c1c281e1196a0d7cb7181c9124627f44d08345074a20ac46688df24f523a60e481e111ce327c48881df29b2073c474839113ba256c9cf890891d715cc59d48e9870a07940ef83050292248c4ee89a10aba2cd4add81ac91cf239c0ef8c9f29b20e140f081e513da27742b6855d0392248c47488eb11ea0d7c1c8833312b6059c0db87dd0fa24ee40e7890891eb327c1c281e503be0c140a481ad0fab1f543e748eb93da505c4d048e98ada07840f281df0e1a1c644d08339066a059c1af81b7060a1f740a49502850320ac41688210fa20a0406b48e791ce27f42e185b90e5607840f288e906960ce419a816706be0e7465a891312f64ddc8a995e491d32ed44f648e791d20eb441588cd11ce4ddc4f648e993fa0d144d048e793ce483c4ce48df996227f2462d01f2c9a418a455d4212ba24e4a3a6c2ad1f99153629589e889673c047d182f31ea50e6606481a886bb324c264431b806a2c0a174c82d0fa24f2a0e5c5b90b62078400f81e503be0094acd96ad0732067c6539641033a02c446281cb1b4622ac19c921711ee0d7c3868113060a0c6c2a683830966247c4b3898104ca0d740728eb905d23b6a259d5ab1056233493d89130ed60d2c29e8aee8637241447388df11d20e0c93d914d2741072e0ce861d03c2072c475890511ce23d41a283830636240429790251f060c843a6431b920a23ac1a2819d193625047b5816d11fa12cc2b98561237e1af423341cb839625544a78947068a0c6c4a989411ab21af46b3431b8a5e123486686c321b9072e0ce831b133a07844a081cb1d0d0c6e1c1819d03c2077c4a089a1068a3dac8c38fbf20163a6418d882b05022082462d6ad033a0e6414188c5131616e40f085c30e5a25aa462cca711de5ab40ce81e103ca368c19c9217122a1c3411489628e9b0ea4462874c8fe31bb41d64399994e566c1cc87570eaa194cb56828303c2077c0cf819d06160ce44b587f1193e25bc4c5894711d626541c385690ab615921ccd59b0cae5ab411a819f033a0e623f8c1e1067225ac4cb459fa0c61cdc0f081df1efe407c7e98f3100d60c54176803f0fe24cec2cf90b6873307841cc875320c63dfc84d901f216e3cc427d92c68733077c185875b03be1ba401789771d363f4a141c28307322a2c1af81e503be0c1c1828199125a07844b587532b3605c449f4a8b925a0e64141839506be16e42e181e503be1cb454581e112d725ac5918b131ed52c8e1908b23201525ae8308b231ef924b61cc8283072a0d7c0f281df12d624b4182819f2d5925ae1af81e103ca077c4b5830702e21d5c451c1e103be3f4c451906292d725ac1ca899d0b8616e439681df1fa23efc3a18fc692d70e544ce896b046e0ebc831496b8b860e542dc872d03c24074805874320250e661418397072a0e644ad8985124626844b58265070e0b443c787dd292e07344844cb98f9e2032494c52b1bad116629793cc850724a41418367076611642e189a513062612494c28306ce07940ef892919720ecc3ab83069973) (ReplayFast.packedGroup 6 0x54aa343c5710d0d1aae24d92148d0f0e144cf932c8cef1944a69467598d614a463d466580fa45c22ffd36b2af117c6a7a8c968ba3012c21e85df16064af2298c68323510ee624d848085f7394411e901e847308e434387570c12183439b83b9203a406c809900b05f63c521dcc2390d0e1d5c33b86090be21cdc1dc8f2f20c2426485984d7047a3ff4727819d1ef90ee634382390eae1cdc1dc806f1e42415c82f84d710d50ee611c86870eae19dc30385f10e6e08dc11e83170bfe0ee42988fc7037648cc16c96b28a6301bc941884b109e21c43fb871b04321b4434690ac877339347228e2705f7135c178867484731a1c3ab86770c1218342f887370d5a01bc39d8239047a0c5c2ff8339033639343328e4484731cec34386ad03b20ee43ab86770c7e190431c86070b5217c439b86af1c7a41746b7905720be08e491c84f70da23efc423884b0d56513c8d991e905f64974828868b263a222c26585d10a62416c2be8291075e1dfa357c6090c1a1aba39dc6ad0cee182483086090c1a08f43578e4e8d5b1824306901d0d0e1d5c33b863f0c1218342d4873720161ab4357c19b067225ac2ff46ad9c6e018c356901b202650a426584d3263a2542356c2431f6a018c121886b1f72132c2698fb100aa4af2355c0532c1d1a1e305860d0cee1aac3438e408d5719dc3ab86090c1a182c829900f20fe08dc18b8fc30bfe06ec919833905b20e440cd83088d0f414c11e900e8cef190431f8b3c8bff18fc303860b0bfe3084319c575093611fa2ffc63f0c72308c319868d176217fc60986070c1615a41c2855b0aca3c64524848913a5199627b92cb250518ce304860d0c0e182c2f88737216242bc83d90190eae43ac84a90ad109613dc74745ff8c7218fc61186070c1a17fc0998bb10c1618749d48775184230cc34688d50f3a1ab435786730912124452480d91d8e30922ffc1cd0c7e2dd431c8c231492071c0e88abb184217662b885c389224f1a2e0c54508cd16fe30487550cb1005e00b8cc48b73005c3f74005802e00122d8c017161d167e00b893c8b1f005c4fd450b802e142a1e1c0170785133e00b84ce877f005c1df4213802e084a273c01719c5133600b892088fb005ca1743e7802e23ea1e6c01711c10e9600b8d688313005c0c44367802e231a1a9c01711090d3600b8858866b005c3f642c5802e1f9a15dc0170ecd0a6600b873a8507005c33b4211802e18ca082c0170209079600b85c083c7005c27341e1802e0f9a0efc0172811064600b819083ab005c1e641cb802e0d4a06ac01701a900b600b8210804b005c016401f802e19ac307847d285d005e42f81cb03c207940ef8171050607541af8017069e007c19a875513f9007e0e5801705060d0c4d04017802e07541b3836506be217c0f081cb03be05c411a85b90b62078c0f282991952402c05686c30d6e197c82a82c50eaa415c19a801f0832103482881ef20a5007e0e58965041e263200bc85f03c2072c0ef8171046a005c00f85c3004a269415d82991f7e402c82f8feb1fd202cc2cf90510806415c037860509a6176441c91c1099a4a0c7b5906103361d54276858e857707541af8283074607840e581df02e2217c0f2834f069224143438980804b24240ea81cb002e00941c880dd120203244ad41d583aa242442f8283074a0e8c3bf81e10396077c0b8885f05761d5c14183a511de075411a8017003e1b0c32880b311f21aac4be848d12ed0aee14183a510be0a0c1d1877c83ab217c0f081cb03be05c42d885c303ca228c14181e10396077c0b882350b7216c40ea865f015a33d414c41d583be078c0f081cb02e2217c15d86bd053a1adc350828303aa1d543ab8985069216fc82f8fbf20ba402c83085d103d217fc33286d111b6459c44f92a88577217c14181e10396077c0b882350b7216c40f2865b0cba32a43aa8757015a0d241a18307157a55744bf896f2316237c1cd8339122625840b388f685070a0c0e682bb050607840e581df02e2217c11a85b90b62007c4b9834d0eae1aac05688170cba1b0c4af46ab839607840ef82990d560bbc47142bb857623be0f081cb03be05c442f85b10b860794451c305060e05843ab870085770d7c1b382bb136d0d3614181e10396077c0b882350b7216c432f89b3015a0d3414c428390be0a0c0f081cb03be05c411a85b90b6207944db838f195e196c3aa8757060e0ebc15d955d130606744c442838396005c01282831296037447780c91201217e45181ca8b3f072c0f081df1f86403c11b9052839707840ef893f04ae067c0ce893510be167c49f81cb03c2077c12b819f11ea02c449a89bd19f2426c4fa89c70a5e260249accfb137a1df467d893f137a24d43bf4cfb927e072c2dc85b103c2077cb568caf016206740cf82592c8200d42cf83af057533e60ef90632c723cc264fc3810a0126f649f81cb03c2077c64f959f11e9108e88189bd225a108c7384cf586920d3c4c04cf1827200e40604ca1846e413211dd0e3205608ec7f14247848e526c7de824120112afe4668c32917715a43b686891d91175e8aa88cd2bca4dc493d429983c2077c4414289897a499c9c885128283050434c867b0aee0a6414481030bad0a2625e82c7051246c455f935a85131c941cd926705920a241b1837706f233d233dc4bd0aee0fec0c745d79942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59a4261851a99e3001c7f74ce984221314464813a99c718fc325802c8eb30fec39085168d031a041a685150986078c38486390eb104161cf8104998b130c28a4cbd8dae1d72657cb03280600d2654c4bd079a256c1ee93e298f70a948fa4c6d89861b7a635c3d7027530de0c392c2984b07d404f93ae9577061455d4c2387e222a2610c577027649242884bf38aee145c386934f1d96037c43d9517091253125d8c1e3099a1914b744b75a79a30725a3cac50a562b2a587c34726b12af625e85631b512aee0bd802487b7128c1ed4a4d8d120f5a524cf6110f527fe1c2855d2291007600e8400858b46b416249fd8a562e524fdc9e70059201e3ff838104ca201cb0e49478922251a4fbc17313eb1f2c00749ef8db2050c26449df8ad2257a4e9c4910ab61e8a376c6ed11b9271e30b87349303087404f961292c3194c3af89610ec24a1495d952a92fb25f44c081d118b126064c08ba312fa271cad5497d93022e8c5398c8b13a625f49e587cf22aa23344ef8397038e2b8ca1080df0d320b241b88363116a32449a18f611869277e5d193cb0f9e45545e98b4913bd25f66458a7313a626044be89df838e2b8a4e9cc8b13022e8c539891518b126064c081d113a527262b889c893a731644c083850756271e41581c913962b8a4c0cc8b1302271c4e9839704e2010c60381c715c6553c3e785310186156c4ebc389035d274e4c089c7191629cc5e981c715c615ac5a491550fc621ec46b876d0d12562434187730ab632442c3854d2d7e2c8c63e49c79302322c5398c59138e546c2d78ae2938f322c5398c5917a6271c571856b13930e1463849c7991629cc4c086830ab60e142b485012d260eac244848d029220ac4168c6d0af623343e8876d035e1a24061848525de1194218969e9303322c53989c9138e274c4c08ae293a7071c4e4cc8b14e6323c248894718b1271e6458c8f14e6124461b8bd2937b16b494c45a58eb600bc2d287609373155436e84c8936f0f5423249b38d0a1c024d8c48d278d070e1c881a305b205fc1ce8769293a0f9c0e149afa86a26b694693ca934f0924aeb405987aa01623d1c56b0f462d224d2c7711499268e1e98460914b1d8c4524119823233a2060c11901811b8e08c86e28f2f04643cb400f8232003a3c2c1190f09169e08c85a690a30464428479382321e4a3c4c1190f11268634194fa933f359c9b991e4931b0e3c47849898dea1bec15d4987a30a50824c2cfdd09820a0a40ec6531039260e1689358929f1c1484b45af929e16ba4bec56b12f92606647855b12ff12446f9497d991e170c5d1497785c20a424b9c83110f525be0f48cbc92cb2334a8449618ca61ab43af495fa29e4de24aed18301ad25363289170863f4554466831f1041252e16c9246921750844859690924b074c48bc38d2bc1242e08c8cf1228523de3ee88d124f65794386816707c523c63b9884890d70f7c23148238186500a404c49929c51ede0d18b028d0f12f4435454183ea4e021dec94b00590eee05581348233150408c81c71249046608c86870ad2156c1de83bb101221f42c484890f6e1f74468939328421a2406f92ff1045222e9c994210d121f6208cc3bb077a1a1c2ad85690232202443e858909121edc46889df1d1a14a44f789051391046644588f102322492478c1c70a810466343855b0a8215a41de83bb101221f42c481191215222e2a086870ab60ef41dd8569101223441bf838907161dac4c3895d0e1a53646d882fd0dfa207498581f50eb6268c3b9888b24d22d1c4f747e58dfa53aa2a0c687077a0eec404882d0a82357434385690ab60ef41dd880910fa162424487b70fba234448b93930fca508434489af0fb3037c97f4541838a1a1c2b4855b077a0eec404887d0b1212243db85410fb223444af88f1092212349e589b1134e25343418b23120a23da4afc687077a0eec404882d1ab9191e32386ce8a831a1c2ad83bd077615a42a0490b839a242a4adc7210e3a00b24a8c0c30ce63092278c4bd2c610a260c384f1115252bc14446878d0e27da4a5c4c328a50d0616883412bd924fe2b188da927b0fc424c9546926b029c9ea809f00492486258902c92371264a0f49138dfa4d72484c4bd19265734002902c8cef0f4433b49058eda1a24aa6490187fa04ea411c9ef0a4a27fa3f2c3bd0776208c3f248fb87e6072a47bc9af0a3a26b247ad62708820f4c15d48ef960612743b180351646072c1e893c291c7040c2dc40f581f603d401248e1a216130410848df887a444244fc0772da61462343c1d1113e1a1a46dd27d097a069c0d288d5030a0ff49ad48d583aa4a7401248c7806a228e58185b901fe275a3f2c8e90fc90ee62b081a30aea3fdc088920707721a741a88507006a155244fc1c91aba20ac4e5892491170ef41dd856d1046483a26dc6e709b50f6e1f8813b2a8e545c26184c50d6e042c15d83db042122162a2813a90d70fc43dc46878d0e072448b47e5877a0eec2a087e5036d217e2b887ed01be06e43f188d72b1a1284aa6468783a21a1a08cc3bd077615043f287d9037204640d74859815a06823f7c0df0fdb0fc45f946878d0e26e23f3c57926b51e761c6921c8ecf07e4324826083870b64aac81e12605041608281c28e9f1b843a7473b811a29e238dc2650706246a357d0e31cf608f482646ad83ea) (q (ReplayFast.packedGroup 6 0x15f40e9855b023e03cc10081910326091c24687b92cde558a123c11f048e064424e80f304021ee4b379126823f080408f8a5a81e703cc12385ef0321091e123857d2981091e0c88d230afa1df4014824700960f82363c68313ce1b1c31c802c9a571b34365863903c5349e2a28460832b06540c68c7a9a2315dc26682bb07f61eda5d8c1612b9d17bea4795870bde1f9e39084cc8bdf1d6c3af86fb0c7213321f0c683157a23d4123931d22de361a123d587072215dc5d887590d2a0fec0c78181030a11fc1eb86c12aad08062be81d3294a091c2be81910426074c3f38d1104021ee4386855b14ba375a100c1910afa074c1238d111d6e060439095870bde2ec410086fb07c24dac14c4d11848e15f40c881d303023adc68085170d0635241fe80db1a65091e3f382470e1a15f40c8821303a6156c0c98d111bae297493b893c9a2315f468881d2848f15f40e9818103223adc920851709860ff41fd82471a6526ce1c88d9a8bdf1d64266418b831614a42f747e7832215f44d982138ac612f40e981a30af24f7425e8161030249048e3873d04261f9a4d9c57d1366074a68ac52915a114fe29f854c936726cc6ae4193908a0f9c1c882d9073a064c9ce94d1053126ce41687d1228605242ad96910186349c4d981910d06127423287b91a29349e4d98191070a1a0c47a849d28e6156cb489143018605242328d15a63a4ca24d9cd11070a3bd41c283ab070a156c0c8882b119a349c68a89b31089349e4a387eb1931345668a84910a0134566149343190534461c283ab105a1f448a181490ab65a4406181912b0e0e440c0948d0eb233f4689802c9367041c08683911d6e0f9c01281ff01b651fc182932905ba26ca3dcc4a307e252940c093130f72574caa385172a86130c0df96e3231908b6344822c99532b144068aac97bf036c63d4acfabfa1c846544a5587be268e06d8464918b52d414f4691988220345f246878bc219620c8c57d03a60644343857d0d22074a3dbc49d08fd1e068478eed02363942348c7b70321171e52c852f14a9064676685c7093a1a0c2bb81a303220fc449e86910d2a06043dc85170a8a15444d1847c8323156c0c888c50f02297404d48c58322171c382849d0afa1df44628d03159e3122462c8c5167f156c59f4acf891a44c2462c55b118a319c46dc52b18f10f6e2bb8cff1a222f7c5f9431b901a29b20c8c5c70aee06442b188f5006a236a0c8c57d03a606442e388f507b6299c18d86890ab6345447943db8b8e064447a855b06361a241ed94d518910f6e2b48ec4863712743418577090a279c362810d0c8a256c69541919d9a0f6c2e381a306360fc4251865103220f6422043db8afa0f6c0e948f5893a15dc1f8865111ea24f21edc5c70ab606041ed8d2707fa34ac3868acf14ce375c68ac52914dd2b3e2e381811a4e0ff4695870d07b6156c2b48d15189212345674d2b8d0606049758d011a66036c6a44d158b8e15a424e86831a2a0e14695870d1a5b453c3b54d2b83024904680875d098659142304d27893a1a0c2bb84810276043408384c51986009268ac1810eb21d54322924109861332661c0db2abe330a0c8c4a307e215dc1ed8191020e120258ed155119a298ea1094ad272528d62bb89bb806a24fa2e3c5c70afa26ec34381d2937715f40e987b7806a1eda2e3c57d0b8e074c1f881810f72145c26184c5127a324c307824704211e063e88a6f101a29122e3c11f01e6171c52e8705227a484453f45c781e615f43c040f38afa074c07983f10302171a079c57d03a6047c53380f3091629f2079c11f14ce06043ac94a51a46156c2f78529224e171c1fe846d08de44e40798ef7208a0ab451d45ef94d61e5451b418b946a1e54531411f8afa074c68a85770316144c26185530aa2151428b811f137633a412385ef0c1e24f24ddc577090e21148c645ef9a2a062c28b870d0bdd2316246966f0a5e14a464f8c00831715f40e983fd118a34cc0c5870d07e217be08f85ee918b0fc41fd811f1a2a349c38685ef8ab65a3c6eb88d9137659ba08fcd150afa047c0e985c78aee144c2a985510a8a589c3ac855b048e33a4243951708471a2424488a0848f151467e80db1a5652ccb0c8d2c823f15f40e9857d1a46345469783f1006a0ff43ac857709e65294699818b1a3a1c9438e922d1a6e030c22b845d1a72030c67e870d0e6e037c23d89e7005a06ac2e385eb048e021c08f87bb119a5a3a123c423048e09744628b1c8b8f171c2f781f92d46108c84d9071216a134c74a4d3983161c34262855b207a0da40a381490ad254bc3b54d378eb20ff4699818b0e3a33f41f88d3708ca11bc6954d37a2de4af40d587609a67084463d4d2f8eb2036c693871d19fa34bc0e98d2b9a5640f2697ccfd01b611bc23d84651a5b279c1f0802c9a570d7c8034d2781b615dc68085151a32130c1f08cfd005a119c23689e69a4715f43bf4d1d834a56ba68ccd010a2a11a42618cfc9a2b15f4a344c7b98f6034c0124d1384ea0a82688cd0b14b9343e36190149a1b15ac6a64d0b8946539a684c195031a0092683c65501625812682c1f522a1340e630923d17e120d643d8835110d2836505852914191fbe3f7934e9a03151495a4cff941a14ac5084cfd8d0a19f40164c7b98f6009267dc55914dd33e6138829a934f269c3574cf5a8f2) (ReplayFast.packedGroup 6 0x15142ee86230cba1d6465580df0ab63434109909a8db71d7c942872119fa4d2449d810113cd11d682b9091047e404a0ddc38f07660dbc1b68b030aee0dac42493db0d5a193432084750db606ecb1381f519fa454223ac57708ea11bc4f39627005906ee1c783b306de0db458185770db6121cb138d1319fa034c22b9349157634740dd93248db70ff42368c7b13ce256c97546ad8ebe1ab44d34005801603cc1c783b306de15dc49f800b01e60e3c1d9836b000a23143af8761250a1c8467e9349054257c498e804f2646034c75b8461157600942a281a100ee04ea002c00b01e60e3c1d9836b06d226a436d958703ea45fc8a88305000a32f236dc0f300160e3c0e389a92c92037c1d9836b27b615dc42489a702ca1934320967f257a1cccaab846319fa151438e86db0a2926a6079838f001615dc42492ff090248c493a858f269207d44d381bb0f01269e3af876103d617aca9549938ec633f44c948c5835623124d1c95b079a1d6a49dc75f1a8a1d8247ccc931a7e35042a293fa83571c840d5865c918b1d6c2ee865d07f6181caa34817887a01c439984648e2f154c49c46af893233f4a0f43e18eca24fa11dc23b07c208fc1228fbc84831abc4d38e59048240aa300c9e707990fde82290dd047e44da1f0cca12011023e03d807104bd002e0058239011d0956138838f26c246a211cc57707e224f424c96270d360cd467183d30881023e00580f3071e023c0c7857707e2589c11c80712aae33f40ce87588473002c047818f07e203cc3b9838f127a126422482298eaa18fc6a08d12831f071c079417b9272490a047cc93001703cc1c780350016023c1388043072e08a40bd83e104aa08e423a8577288a063c2a98d2e87c309c4392818725d60684141804d2c6508e6079800b011e1dcc01a838f072e08a40bd8255047215dc36f962707c20b04aa343e1826623e480a85e10669095623d8600847303cc3b980350016023c1c78397045205ec4c58238849f16d432e4239838e0e5c0218271071e15dc11c8133288a46c42d487210cf618341f042398aee037c138847b0d3a1a6cb13802d1a7a08e40d0935b0f724aca11cc55b02ce4774548422984e2569c05980490e2d05ee9148397008609c40bd846d0aee22a449f8e9d2cbe06140d0417b87ee0e5c711817b0e4a22a40c392eb295e06840268eb282f70fdc1cb82711d3a46c4114408f801600d40798773049e037c0e38b8d2a7254542bb82550dbe05ec237893f0ab640543aa8d410a22145c4628167282247741098239011e391211cc23915a1084e2ad8213155505ee5c69515202a23e40bd85e1260e551a12ac98b0ab634346a1424f801603cc3b98577049e1d540bd92eb090e0b2c3058c7b0cba504406d94de849f03cc3b9800b038e2e341278489006a15dc49f82550ab6545480a81712d4a26a424342558ab615a46a18b450b121e8c43d8b0115fe14a48bb9056849f03cc3b9800b049e05ec97f424f81e61dcc0058b8d2a2a00d4127898b042e4052127c10125fd08a60c295168427084c3d185290f2a2b4210bc577127e4bfc240923124ea01dc28c858f134602ca0bdd231102d002e079838f001609c41cb817b2322085c06d80d315760a0c26285771276145419a89e712b5085e1c79191235233e433e81f712b64bac141417b872e09c401a838f24520fdc309821d02f6036c0698c7b15761ee449d81a119fa24c4980417b84e233e410b91f503ee24ec012400b81e600d41c7800b02f601c40e396492426555c08987331a7a45fc14d867d034e0954127895b12221d7436b83af06f905ee68c800b014e027c63d80f3038e1dcc0cf817b034a15dc975961f0e1a115c8e68689138612442468ad104522f1268cc00b033e002c053809f18f605ec26280f3071e051c1b882e3054232f63ac8cfc85c30a7c14d8cfd06e231b2005c0f3006a1dcc00580df038e5ad42bb893f05c21d5c3aa864d0c82350495e8d4b1a321b6e0b386db0dbf12442468c768db7156c8ee8aab0327156c10985690f2a2b440c98ab485c3071cb5a9649071e4c44130825f02ca01ec76e81a100320ebc65e837c801703cc3b9838f00161d5417080db01a62aec28b92eb07fa31ea170c6410c9a1d543ab8d1313ce4bac01682cb09861b7c1708c7b048e0422005c035071e4c44130825f2b6607e400580d3051e2aec0d083af0f7231ec0b2822101064d6c28b854f0db51ee60d291d8801709840fc825f262200d43b9838f1bb60ebc581800b0aee470c3dc84870e42344a6a5c1f528ba45fa6a3d1c3245a145a65ec187245632f20f1c5770ca2128c1f886cd0d9e589c34a81e283d74a140f54d458bd6256a34fd3dd0d3d34fe3ad875f0bba34fa6a1ca830f2a2a326a0c73300f20ff428b4d3f8aee1d7c288924307f6197269ec2a10bce0a6a69dd1ad2bfd34e64528cfc9a2749d434f8cfd1a2534de19a81329a5f15448f7837c9a47553401a47b98eba17ac1f0400b8aee1c943ae83e10e120ff400587b90e3d24e626191ef293a00b236dc95b0db652723dcc18d054a33aa1f0d62d0eb9091e8e187550c1a593c28b42138ad2162443d915516921e5456c42018c9258520c9c55b0a5224e20c8c6532c29047e215841f1cb903ce07981910afa084a079c57d03a6080408f8a5701e62964295855b0322064c9e68a46823f))) (q (ReplayFast.packedGroup 6 0x97c12d845787f61e9a12dc25f04ae07e42df81f503ee15dc38b85150a2202040c7d2eb18f5023e1f88fd5011d040603a819d1a8d023e1f88577297624e4932869e800b03cc0478bc300090216771811b1c890016080808f000a03cc1c78085038e063c4d38071242624f424c89332aae1ccc69e902d160a1a0c93a83b30e02067c9ab418f99260214080808f01e6063c3418577093a1204b529348831f03cc0478101010a00d410b84890aee0014330838f1092509c0e3819d04b605c4b5288f9090d0216080808f000a03cc1c7818f08ae1a0c04295352aae1274ac48695109201f403c85eb1a22197c261868e8bd715dc2d685df231a1aec23044578202001422b893d09320fc43434457831e021400281010cc203cc1c7808f10924e642f586612732090412d40858202023c079838f29fe1e046cc8457109215dca8a8d1d01090b2e11f88bc84b7156c6a187a3161108063419344832706740cf809f14990406079838f011e21242bb82cb038e5ad4b2483b306da0dbc66c8101127a02c41f88ebd04be13a44c5807904b50406079808f071e0ecc2bb836b038e04040c981f522fe556c9a44193811e03cc0809589071e0ecc1b6857706de33640e382cb01be212400286df0ab634340c989e6820303cc047838f0596071cb2496b510923af408086830402344412d84c3030a2402080c6df02010b2e649857701e60e3c0478849000a2a84ac484870596470c1d988b302120da45434aa181e6023c1c783b306d20dac9ed8aa109120402550c57709021e041fe8a87833a067c526d39d18f5279ea628d0d10f62aa457d8aa0854b0a9428b49c395761a3a4d4c6490059262e33586071a6124ce8518733053523e693b85168f270e5445246db81c603843c9408f81e60e3c047827100861b6c298868301b60a7447c813321b6127498248f9811e1a6436d4767aaf648a2396c2270e590cae2bb85170a2631ac19586170aa656522ced66907c50a7e28b8c6b0e1a1a242ce408f853e126404746878892110c2ef91f0853f03cc047868707e215dc1c7829f00e2071c0ce847f1b3e555a360c6b70aee342a35dc5450a351a1e04783f10db624f435b8448853f0fc4343408f8d760a7c24480f3011e269c002838f0afa1de436081c72aae270c03d8d0e853f1d9c246857d01e6023c35d89a7000a1de44998577071e071cb5a8b3d053e21a480a935f2da90a7e35e86b72c1e34a414f476781e6023c35d89a70aee071c4e196dd25e63a0c23f46638b5a198a35dc08f135206743b386db0d821aec6358cf32d4a0a7a3b3c08f135203cc0ce81c7000a545c97980772d4a02cc022829f0d0619840b8898b2106156c3b3852f11f1270e2ad89c29353023c07986db1352122435d89e71a1e4bcc9df49e78ab6071c4e1cb090f462a424d4c6db006a023c71189a9091a2cf44f385771946405443492f32a2a49940c38cc90a3526a636d808f20aa26a4b6e89c325e655ac84249a98db626a44f3c6b7293126a6047855b20aa00144d49084810b036c0698c7b157602124e1c2491c8526a60c787670e96420a4d3c1c72a7123e658087a3150d1d9e58387a3151d1cb639483388d5b128cb02417599fa096a047c17501e600141c7857d038e15dc3bc86832aae01f404786b70f6d13a60d0851702ca3544b3d42a589861cb213ac3c122fd05d613a80b1006a09d40ba80a7013e31ec0d28b02808f012c02384e880e701cc03b935a84eb05d407983af000a0e3c2be82a50ef21a0c3b3955f032a23e4393872904ea00b415089e701a61adc0d093eb03a917862bb893e854b15f40028779093a15f400281750ef20a9425e8e2301a62aec0d0890103a90a9600881f704c25b6c12b4175854a05d4267c187014e1ab222ac19511f105d6152817501e60ebc002857d030e1de434186c30d761d9caaf825f13ce23e411189a6854b133c05884cf02ea03cc1d7838f006a029c04f819d033e31ec0d284c50aee04ec2aa83fb08aa115c15244cf992605d424e8005116615dc24384cf24ee184ca8985e084eb0dc413a8337134f1c9c016493b9842293492248f986720cdc16f822118f522ce8e188b282eb03cc1d78005071e1b6c341955f1276034c55d88f902ea1ab604f86ac82eb15f4341955f1276034c55d80050ece06844998d110e0a0594393817491f31a0caaf80d3157623e404f819f18f6351c9ce820105c6344247cd55f01a62aec0d088f92cbe07d4988967b1b0e470c5ee85169277388c14f846501624c7249cc3f1249d23e606d8c7b1a8e095c003828f0f7106360c68ce6854b0a7c15081f503f20dc41528939028d17868e885e09167356c2f046db800a15f43bc46ad833e339c63d46878aee12022f0c25f0d0e095a267c25f04ae17842c0425b854a133a005c25b11664742002c0f3071e002caf080048bd709044c5434d81625282002c00b01e60e3c002834d0ca618e432283b306d60da42f784cd0e3a57cc636434d801603cc002875f0ec24a141a68721269217ac2664005801603cc1c783b306de15dc49f80050932002c079838f109200140d595150aee0fc4b1381c71926037c109863f19fa23e4aab80790dd2426cabb8f7f28c6407a109c75f08921c840508cfd2aad06ae32b86ac800b15dc00580f3071e0ecc1b7836d038e00142448b0303761b6c0d58d3f0eb6) (q (ReplayFast.packedGroup 6 0x9c458547158f121ed237dc68923991bae62b870f1835085e3878dd683cb07941bd82168dd3122c2c541bb83761baa36fc69b19c51aee32193c68d3f12240c7468181960302321c4890c271f440c7456f8ade162a2f7c1fb04c117ae0a7814b018116ae46691552bca22ac0b394b88a630e6c90e450b8d322784274c10309d102be10d80af294113a6255939689b3162424484cf82061a649cb44578fae4ee222ad48f0575108e1f883d687ef1294ae943e19a3e1b221edc773224d0f5e2bb8eca879f01049644101a4ea04021e1c2ff19e10ece21888de86db0e543ce434d8ec6334a11cc74b04710cae002897c85f710c444f42e18ea62f72145d24d19c90a062ea83ce848f0e2c14042418bd227e211dc66b0a1508e6122871484630e2c1454229848a08c210bc3910785084e1c2895e83ef037c8b241e381be3f74910408fa976023c30788fc837745349a141938ab60e1448c418f91a21f74445417b8f8a003a06ac0d522fd04ce2b48bb2821f561c37d802c820348c42c740f387123a8a03fc207035d0016079838f00fe0e5c1d980f300fe15f4002838f04e21a0c14e853101b61dcc34c849d0ece0a0c09986c9021e069454540058afa1de400280f30ab601fc0e38239142629f4533848b1be501fe03f8101097a05ec34784a31211062e2bb91c3032604ea0bdc57713760406079807f071e04040bd83b306d600140e388490ab6063c0fb8a0911e60d6434480df037628942bb93bf2a2a342c1fe818b2b3202ca0ddc0f300fe0e3c080817b07660dac3418d04831f05ec08085ef00fd05ee002810102f61c1453f9211216905ee080909b01e601fc080838f10922584a8a80f3071e0ecc1b580050aee078c533802f0a5257c450f8681033a062a080c07f02f6040436186b70d7a2774014819f2a8e26cc7f541018376067c0ce80f3071e01fc0bd818f075e1dcc2bb81012dc60b649798cf4820301fc0798773000a33ec0e381f7037606741c7817b031e2894080817114122fcc1f896a483ef5a0c1ed41bb80fe00a40bd418fa62207d4a41819f060a0b64080417b81e6071c002807f19f61dcc509817b07e2297447983590d12037c0c786c325fd063e00280f300fe33ec0e38a130ee605ec1f88a5d1bae1c3453f92110e0a05d20bdc0f3038e001403f8cfb0ee60f6c479885306b105d639c913280ff01fc0ba857702f64bcca8a818726b505ee0bd807f0ab606ec0c78a3512f60db40ce8240837705ec2bb807f097a05d433d8d3f19a20f844d1417b82ea03cc1c783af045205eca8a418f80fe0014079855b038e05d40dd93bd140501fe0ba807f01e60e3ca8a839502f7061ca8a92f30656550c28b407f80fe05ec002817501e6156c170818f07e20db4120823b033a02a43478517069a48c493b878b0411063e3308a5d07ed062e17d906282f700140ba80f300fe071c5128577071e062c1f8962702f61224240893d0426181c689898b1a82205c17d86e882f7001407981c70ad2156c0bd81f70b12037c43d88cd031d062e002817501e601fc512855b006a091c10b84890316426a123c175000a091c120818b091223121b7cb8d2a2901fe07983af0ab605d41c7822925e654540c3807f0d1e0cac741834c80ff00140ba80f30ab608a4a8a8b8d05c2061c1d78a5d2a2a4bcc1c7807f134e0caa114c57d04521de21b6c3f10aee05d42d5834d0d1e14440c39180869b0fc407981c7000a0f5caa680df091207da170ca21142a288c50f868d0a5623ca114c0f3038e05d4002838f05c2324c49e8a2504524054050819d0e661d646894229927a08a464942e1800a0b8210bc9a7042d0b862ad8a7d14ce122c3ca8a3a853f3d0411f8f1a848f39e4822823d21b901fea8a96f5261e4cc403f832a840b1a3447941bb943a288450a81ab89161e520c7c93b02ce0a7a0bac17501e656e41b6836f160606ac0798175038e00142ad818f2c925ad42bb80df071e21240fb848903760fc405884e9089201e4aab898b08fd06ee52e81bb06b2122c50541ab81e605d4adc836f06da2c0c0d541f79a1a05ea0d5c0f302ea071c002818f01be0e3c42481ab0ab607da0ddca4f279a29ea0c9d1c32d8d063e64980f3071e05d4424818f07660da41b593db032622cc102418f81e605d41c783b306d64f6c1b68005006a15dc58181bb09020ff463d845725d505ee5078795140905d6079857d031e05d4123818f01e60b8405883af071e24f41f88ebd24ee136412b825f03f207d4321817a85c30d3475e893c82eb1de41c7839502ea244403d82232aae1ccc4998cfd1dde25da0bac725037a546419c871f06e20b7c03d822327b605d2123c0f3031e037c002855b038e07de5338a7d142606562458d0c831f324c079857d031e0654267838f072a088c0fb87250ef107de22a80db03ee098498c82e0832b063c8e181951d264efa102c55b0aee120421193be832b063c2be8195048e1de20cac18f04c24c440fc80f3075e0e3c8e18577090e184c8e887170409063e0c784cf04ae097c0fc81f70b7e065419c425b94fa4e54509418f8aee03cc1c783af04b6063c1fd84870c1e55fa0c7c57d01e60e3c1d7825b031e07d40fc8577006a001438b893f033a145422bc70d0ab6299c6eb93ed0a52122c535418f8aee096422b838f26321de43aa82e101b6027c0c7425b8aee) (ReplayFast.packedGroup 6 0x2f1c5d88bce922732c45e04729830e1ca419c86190a2d22ee1b48e24916300e406042e9978256ac5b0420f841e0ba40e38bc08f3f159c60689e316d91bae36e82e4841f071c10782e917e11abe9e48b7084b3096467696508c8f21f474644af892222c21ffc1fd2d710f9e257864684630d34357420f838a083a116d6c10a4a148c623420f85d208b40e38a5b041e156c6188c5d042e0cac118420f841e29642ad8aff14b206041f38dd7279a1c344408a4687cf296429585c712f6295a107c20f0656156c18ec21718c1083e107897d063a1c3444086ea863b15a42ad876b1bae234429287d127962e1a107c1a31d6e0604107831d073a1da414c83e7014e5a7a18ec31d09120ffc4898b0118a22dfc9a1879f27950ffe2b484cb07fe0c84683966e864315a42ad93c9279a2e1a107c181034615f445d877d2a2a3dfc190901f1226083c5808b2692272c0460a48bb83020e743b496e52dc50c862b4855b2a2a407c1ff820f064224a459743ff98362dcc29593c8863b15a42ad93c727da2e1c3888b72845b071c11642af8a3a4f22116c2e9045a0abc002897d0386296c2ad8c3118321c646eb851d0a46313c4898c44855f296c118c5690ab630c45c2826527964f1c15787cf0912123460c88cd188a483c482897c845b0ba4116800512fa0c740e1855b183a314c38c83fe845b0ba452d822d0052081c5c48087117508b65c48569279608b411848bb8ab64f2c06487cf13e2233406f88ba846309949e38b9704610abe16c87691102368c06f870d041a1dac8b182ae842308447644b05893a1d043db466d892219b49e54b01960600d4484c499121225ea4dbc49d16061d0469142e9838a0ba24a9c0d90d065a9c4a9415b9d12056c0a1873c8e831a541a682bb03960f7498f46e9a27e43743a0913681f714a437440f5896203ec07a83bf136d0ace1c194d684e709cc8fa42b1806a16e2033c2b1056607640334aff842e25f257dc52515a3335c43d88cd1625085e2928216946724545cc47eb973614a45c842e985d228cc53f87eb0656159c57d47eb834629fc2ad8a312b5620b441987d110525a449a380c312fa32bc3f58a6e94670ba4519832b0ace2b4457d8567099a321a568c56715a22bee2928dd295a3159c2ad83851ba6289c78c852319321224341941f18f128ce1748385075620cc414882d0fa228cc4be8a8b0a4a335a545d3cb175928ce1c283ab106620a441588cd0ad21db4344855b0b121224246954d22962e4a432c719241e21946df45658ace4f1a1ffc51d1bad0ba617483ff0656159c2ad8565042628ea2b2c3850ac9289e2488877870a156c78c43ff8a020ffc51d4501870a277a174c2e9175e28ec43b832b17b20e142ad85670a0240c4246851d0d062f1c5918bce90ef2f641ff8a2710ee25f4ad6968f241e1c344408a3290ef15a45138181151658d21ffc91516c10ba6174832b07fe303c2b3855b070a374c28085230a3a12243418bfb283e300a31cc6fd064e4c2c3ad876105ba18e439a43ff85d20cac43b856707fe374c37e852326ba31da43bc31d07ff159c1ff84cd8a3a374a1ffc385075620ac466968f241e1c344408c2c863b12742bd81a302c25364a4486fd0ac621dc275834d291a001c69988e124ca0ffc26642e985d22914174831d14f92a869078a4a863b28c41329667075620b44158803119a15a43b6968f0f1e1a243868ec91102037c18e8a5285d30ba41d18ea3075620b43e893cb16e10ba61748385075620b43e893cb17550ba6550897d070a0eac41588cd241e5a3c386888116f60ba41d54aa18ad206041c283ab10562a2e466876d2d1e1a2438692411a021544ac3818103461d6476481cb07ce33a43df8d48950f1a2449e4a4f896a03643418cc112a5142e255850a897312e422448d58ac62352526c59f13ba0efa510c4b50405287e444834d19f928764de84c8942b05e4a5e4a0987363d821adc0df06b5281669185e090c3047c430407b80f6120a0a3c361028d27e61c9837c823f27e408f87d693f3106421284271cc127de73796ab08263992430c8611cd90cce2f890ec83e307c419947158c1e00b2076c4a5011d019e033871501d9146e2bb8abb0a35033608c80cc93cf47d401249e58d32279229bc3610a6d27860f48fc693bb0b7c0ac936893771e3c4088b0e92a31f3c2bb8b1c850f595c4684285850e254414249b38272054406048078fa2201c0d449a7829a27da4d1c2652b56506c143497784ee0d9a4b2c0ab0ca64f9a4b1c96307511b8e0f393808b4f02acb0942f78f2e169c37182d505ed258607f8024927f3b3c9b545ab92ca16aa45ec3851179035675b80d485f30e240d886e705f124ee19e91ce927317c49d24933813a009206ac27101a91a1e25280ad07e21a1a47ec15702ba009206acc2501a909d60fa827491f309cc9bf42d7a8762032090c1212b5505ee0bd815483bb076c0ee882083ff07fc012400f85ae003a46fc34f22d119963328484918b1dc425386991a5522f6406834925d922ce2a1938285573ebc155831e913f4bcc06f95408e370cf4168871a9117463c8cf46878d0e5532429c597219d1bb638886ec902f0cd49cb47d7a1f644842108e6e8f8b1a7430c846f058d1d9e1c887668f6b09dc01247a7ab562e8a298c2770a611e761b8836306111d9e0fa8cf88e2f)))) (q (q (ReplayFast.packedGroup 6 0x28c2152c2a50a2518ae31595c890d7158c07f80f9077e21ac01248c7a82e30b2402cc3d0922294a3d3c21715d91e16624848b18bd019e033809b039a25f222acbad16164f345bd41f78caa112204dc067039a07dc04d8067041e2b7c00284550ab600142bb849d11b2063c3e88b0b27961b16537852b14fd07de03381cd03ed0fde1fb8c830a5e31921fbc52b0a5231d2189c52f171507de2a6809b12d200142b581f70626156c1fb8a6e83ef156c0fb8a7d0ad650d43d187e30912123446b890518ed07de002856b07ee08142948a3114ce1a3413281f719250c4e53589af1731026e033854d041e026c0e683128d1f028c499466d95d606ac56a4313800a0c4c22ac773291e2af4ac38577093a23d422a82bb2d6a4e1c3db92bd07f6072c2324313957a156c00283130cda28346188d1515b119b6649893d07e21264b5a9387100a58642a2868f248606640ce84490ea649fc185409b839a026a2c5c3bf26fd11665768ac108b22b5204dc58b0ab600145098a9f27962b7c3e8967d0135162e00289690ab60c4c67f8c3115d214ac56c450395d6284c3368a9e862715a41028a0f27922a720c9caeb1862284a033c0671226162c0c98c5912fa0c4c2ad83851b6251cc58e81af1056030cadb87a6862712d446383851d4254cc32880ad089200a41f98313250a262436241938b16244c03387850326156c1c28ea128e65afc41181ae832725f42b58c9113d631f4295850303262e8c1a7868301b253f45a548c78ab231f23c2c58b18b11b160e586c48b17019c489858b0aee0e1458e932c8b17019c2c589130ab623d43c289b7118e314a4dbc57711b315ac58485868f0b12742bb95870f0a26dc33d800515fd162e48980670b163adc56f8ac90aee32c459e8a6311b21e8459a4b3da2aa20ac59ad5ab16172e742958bac8b17244c03385770b1615dc2b596cd1612161cb378c93127a037c344952103712c2658e887a960f02ec0124ad198c214bc6244913841e2b8c107806715a22af44894aff8396510a489c067041e2b44566849d11ea2bfc4898add0a522b5254bca990a522a5a489c9132ce12bfe4a9832a9227244c41988291e992b465718ad115bf15dc2c5c58b136d2b46b3e8aa69593127419587e512a52a9e59f8acc84271274230406780ce323c033854d041e2b8c1098c58954714a47504a47a2aa11c623881a080cf083c0338c5f15d6156c1c2856b1aba1bbc415848922aa23340dc80df2b1a4bfa033c54d0a02019a109c56b042524a624589029227156456e40678a9a019c4bd87851d6e156c3f28205118e06ac62048c78a5231223f2c49f12511e163f288c687ef12443d140678a9a019c1fb8c590ad632c41c283ab105620b48aa87d10372163407380e90ab65a4cb488139007216e40aa87c113d61e122dcc52b19210fde033897b12260fdc65885b912d32ec451a45b9993214ac64243f78ad632c41c289030756122c41591550372163406f816707ee00d446d85b918cd244e62f896912250f6625e857707e21294056844307b2270c07c848092d325a41bdcb0106f6228a4b4c49f2cde3adc494c3f1015a324c22180ff01f22a8a489c57d0f06156c1ac80df093e324c624848b224d019e107854d00ce2b7c2808ac680cf083c2a6897b12262bac033967d0d0f2c042c5c37b0bc1019e2be87830ab60e14b4983ab105620b441988030fa220a4b48858b0916019c7058b0080cf030c0a4811500ce09d43438ad480cf2b7401c814d153e2b5413280c7127a1a2403349139596244c5a3852f02c212f4ae68ac292272b242ad82048c8715ac31cd3c70c864f2a2a6c0ed175d140e2ad856b0a5615341ac8193051a21f403283450fa224a2076c913041e03b41c68969148e1dcc0e6898d000a0cac31c8aab176e5bf45e787190a05291e4b4855b155607341958a3b148e15a4a0b93ed0b121c3443d91552bca059c1f18bb691770e3445d832692d30e3455589690ee62d845538bcf1b6253641938639000e0dcc66c4aa7839a28ec2658aa688ab1274ac3845525fd2a9e2ad93b90fa215ac9e393c90912063cb7e4a4789222f624b4c1cd155615ac51d8b610b862f622a0d4d905fa3ffc40e83ad8b4e02ac91593e485d3159c15740ed92f60ba45e0855b041e2aac4b48391022a244c07694d90dfa4c2c0fa8bb716120d0c1d689a7105503b61c2855b12d204545e780ed0a82291c5c68bd313663a32076cbcf0ab615ac4b481151366161cb7e8eb701d926ce2ad856b10f626cc43e40ed8b0e16242948489178e036407680ad29c623e407f8aa387aa0092174c97b1226083c174816129b20bf437e8fff01564f940b38aab0b1a455443d9333157a2f1c4738bd29507194425c42e9841e2aac4bd8bcf0ab604541744a4792d204545db89a726590ba65e089690ad60ba4415882d136745543e896930b1a06e44d9969093e314944be4913841e244c55581cd17b627c4292852f0a562f4c5e393bd179d27c651d856b0ab64f2410b832b16c1269e2b5915522ee16340dc8a65166a05a4458417b807205ea494c38b01ae031c0d68039134d244e489892917b614945e94929841e244c4948cb1177e2b445dd497b841e3b32494caa315522a9c292855b19ae21f444387d10f42450cb4885930292030c54182752b562a4a489c20f15562f6c489852f0a56) (q (ReplayFast.packedGroup 6 0x156c2b595ab2d2620ac41691550fa216340dc80d700ca04e406580c702aa03bc96987c086270e6c4a5402980260c4c0148a9e86f302b422a40fb82a21faa014c3130052156c5188b9d039a2e2410380fb1756140c585851d0a522e8c1bc8b928a0715ac2c3887b106a20c45bd40fb92b228c42b582a71366040c2c48e8d01f612245d187ed172512e61c58ef4862712e418980290026284c0e68aa6801f15ac2c3887d10f60a341ac8b211042019400744b98626156c2b5858710fa1f4443d915500520a9c06b96af019612e453789070fd512e62b58587110e1e840e684b92b56314a25cc56b0b0e21f43e896af029a073406b80cb071621ec8aa82a71d4226d43da445587e253e2189c3130052004c5098add0a3a14a45718ad51d6e1f921e0c83126590de632880ad07e212e2189c56b0052156c153831306f2314c4ed95ab105620b4b4991550fa216340dc80d702721a021bcc56b054e147429483792b5620ac416969322aa1f440a48151029a16340dc80d702ce03040d08907015a27121bccc591892283c52d431380520c4c0e68a6f0a3a14a45398a672b0e3adc1f88499127a235436f844886271b140818313190e147429485b9141e236a189c52b0a4a14bc6338c7d094a1fb2014c31306f215ac2ad80290b0e21ec08a83c112fa140c2b5858710f645549d68b7a87830de42b5855b0052161c43d9155022a11540099587136e0e341cb88f328420f5c34480df07f60ff416493d106e2171447e955886270de42b593c900530de408a857d0c4218e43218313078202c448b80290ef1190e1bc81150c4218e4009864312fa4e8c2f7462186f2156c45b81150c4225f428e8b9c8c4323dc5d58b9d092214a431094c91726059c34b49b7822a3b3247bc5af13b22e2245bc379116e27642ad93b90fa221f43e791550ad64f1c24881150c8625f49d68e8d11ee30a2321c64306f122de2ad93b90f9e1f442b593c710fa16bc08a88b70d3e25f245bd155275a3a3460a850385b228221bcc1150ab6004c45b8503136e2a5c1bc8a9913b2147454e8a9b09222a1c45049b7822a22dc4db89d9002624b64968aea936f04541bc49778e4a30da281c8b700260de44ec8502916f004cb3e8455916e15ac9e484549297086cb7144558ab622dc08c894b08a91fae0a687b5abca0304a1045c78f8a2e821e0c5af169504661e087eb02c2197c08c87b512ee25f42e3838d1f22576a2e3d5cf0b8d25de3da81190a4a29fa3f5c7b502320f0452e87eb14d11ed631c816102320f044bb8379071a1ed4aed8375126614945459661187d25de31c81190782004c766838d29de2bb4292852f12fa235456a4913960225f236dc525175918e61e081190db60de43da89130ad6004c31c85ef12f9244e3e2897d06261fae75b88d486271fac295831291ab15dc05483f1050635823e2c51d0a4a2e6a3dac38d0f8a0f0236dc119002659f208cc6db0cbe0f0400982e70ab61ed42658161142615ac2c3887d0fa2296c1c695db05b2241c5188a5311b225a406380cb051a0d640b4811919b51ed636d855b054e1ed42b5858710fa1f4446c8907146229bc4b480cb029a0a3406083588f6b004c50986db91aa058432f83c100261b6c1c695db05b21ed42b593c9122524ce2f0897c92272eb45bd855b27991ed61e088d502c2004c32f86db071a576c16c8a9115da1ed456046db922615ac36d4913939e2a5246ac8b70ad64f2432f88b70ad61b6c1e0838d2bc6156c16c84548db74f245c4426f8db609ba45bc013139e2a7a3e2c2d92bc51ed61a390568e5f1494538465f87460de2315c5ab10f50f062be8013116e0de41cb83c12af917be56b851d0a4a505c61545d385b24df41e788fc8a635b6432f43cf834e14c21e0c0130afa22dc1bc80292bc10de62be81d3002707140094363951629fa009d471002509e62be80290efd004e0e3839f034615f400981111fee5404a54819d0efe09e4a7b88d5066a1bd4942830b0f3a536c57782c284f33fdc0be817729525404a52857b02220e7c0d18db52bf61ed41b8836306f209dc13c83c10f3a3224aac8ed52b9217bc46584650d3a1f14ab64281850246f41e741b3843a0972078d20f1859004e0e38013046a3fdca529501033a25f4397856711aa03c4a6d830b06ce07f495f83350186174c5b0862a81e3529408881c703660a9c49980f091ab3fdc0be94a50af604441cf8485090e126490d917122ba25dc16640f192fa159c2be877d16c218ac77b8e79022e03c4048462b8ab6161c43e87d112262362009c39f002604447fb817702fa57ec1b189b68027071c2be877d073e04447fb94a52a0252a40bb817d0c561ed474e801306e20d8c1e08c891ffe52cc46a909b16c325f42be966b0a4a14742ad8a7122962e6a5a5cb7f0a562e1a5a3cf7f213613ec85b4b3d94a620149e38b7a966b45dc41544e98d3213a2584c4910916299a02cc05900492bfe13b80f701a247d2564d1b119c129ae1df8464941f040c6494a0d893211224f5c4bf039526bea81887c8f67104488845ef8dea0c044d74085810a420a078c7b301e1029605285ee938f271c3af49b79d3a1ed41b895e8935f478c2e747b58f6a3a724c4cf9709fe441a1ffc37107fe17124b4c38b0ab606b2499c6ff0dee0cd2489c87d0fa221ec466855b2772483c5bd48d981ae) (ReplayFast.packedGroup 6 0x19c2b381190052083c1a7411980520462090d417183900a62ad802905ce004c07680670242056c188821f02d60b9c00980670ace05ecad5882b22aa23340db84fb2d1d05ee173801300ce148c07b84f32df6312437e8db5015a09e4a5f416b8ace161c43e87d104ca081c03f80cb001f0a340b5835901ce003c6eb415b824200a407b82e70026019c0bd821f0a82056c28e88c6843f0b9c009812112f505ee173801300ce00a4090815b0a3a03dc279857d0efe231c0b086fd1b6a1d6c3b08641271a1cf20adc567051a161c0b688870f4256ac60e412180520b9c07b801300ce03b4090817b0a3a07341c682d9064e056c537417b872a0b6417380670ace29242c34121805203dc173801300ce03b4090851d02f622ec0e6815b282e292a0bdc2e70026019c0e68567282e2cf2090c2e7002603b40338937051a05b40e68a52805300a4173801301da03dc033856709e6083c2be812102f6148c28e82b3043e2e72159c57d0efe0acc1c282c30dfa36d4a5f8b928587257c5cc42b38b8e2df437e94bf1b6905ee014812105ce004c033856728462e22090c2d905ce03dc0098067071a0c9c0908e8d173904861ca82d9149100a607b82e70026019c279820f0afa00a4b6f8385024205ec10fcdb5103a0eb40e9417b8c423a82090c02905ce03dc009806701da15f43bf812102f61bf46da82db24921d6a014c2e7002603b407b8067043e22ec0e686210051087e173801300ce03b40e6817ba82e28a4a918b7882431884a0b820516f103de07b82e70026083c57682e70026156c10b806681ef0b9c009806702f6087c07680f702c20b0c09085230a4a31e415988590b3e500a090c52518c2048461f42c385ce004c03386db02f7156c173801300ce159c2c388870f4221f43e880ed051a05ac1ac80e901ce087c07b84cb058656acb5780d7136a05ea161c2e7040e06b40d7895902f5087e0e682e70026019c10f80ed0a4a1b6c159c15b14fd087e2ad81cd05ce004c03380ed051a059c1c680f709e6087c98583e30f16185c95c421f851a05b449b8a52837756aca0d82b281ef0b9c009806701ee05a6292851d190d03de0b482e7002603dc03381cd19ae221c3d095ab10f623349bb8c60801f1c4c007416985ce03dc009806709e616e42b381cd0ab6374c28140f785ce004c033856709e6083c07b8ad7069e04661738013041e2a7a07bc55b05ce004c03384f3041e03b407b82d90232056c5348cd7051a21f444381670fa21e84b5795ab0292296c1c6859c82b726b440041198ab613cc2dc8937146103de2ad84f301ee29a4146816d14a503f610b8a5881ef156c27985ef126d00a649b828d02da28a2009c02902d236d437e8013157a046416d80f701fa056a08cc0130afa5054009802902d236d408c821f159905a608c801315da00a416181bb061e03dc2ad81690232004c5718593152106ee08c801315da05a41c28119002606ec56042c38cbe05a608c801302d20734566416982d20464009897d0ace0b0c164834fa792284a164c52515d90b0e08c8013153d087629293cc82d31a5c08c80130afa2b343bc8916823300a408c81691b6a03f416d80f70dfa004c55e815b82b6065a07ec1610dfa1e7407e821d26ca0b0c1b4832682d305a41648119005256ac1a7882b16663a220b4c3ff059204640b480f70b890ffe164811900523adc1878169069f156c2b595ab105620b441991550fa220a40dc96910b12037c0618489026a028c04e831395fe0092187c31308e105a60b4811900520b242b583ff0b1a059c16d855b069e136216dc0ab27c90b26014811905920b6c23881cd0ab625cc36f42c98232073416482db023205a42ad856b0c56136216dc119039a03dc16480290232073405581610342059c2ad828d2b9e2b420b4c02905ce0c3c0b482db0b8a132c15380ee8b27164c43193468b8b156c1a786c517450d3e44387a111822eb41a78afc85b705a408c81cd0ab61b7c16d82d90736292216dc169023207341644169861e0b9c0148119022a0a9c23882db02d2132c07741698ad60ffc0dc858d0ab62dec4ac8afd068605a453288b12d2511c675b816105b24df40c38c370e5a51b40d087270dfe04bc051812b0b8a279a16dc02902320734187856b02c2156c25e8c6118be307416d8b310c4e16241a3887f2b9e1cf43cd8ad10e9d0c3e0148119039a0584055830f01ee0b2423895ab148e20aa238c3ff08e103de16c821b27aa4df4b1e802501ee09dc6db42c98ab60b2436fcc59268e3182164c2c90d0331640b68c1c861f0464055802902c20c4c0d08167061e16348aa963507ff45544158bad11ba2dea187c119039a00a4164856b0ab6162416dc3d90f090b262b587da823315f40098029023236d40e9821fa9b207f40b086fd0f3a0c3c1c68397064e0b7416d82c88233004c2be81d30ab61a044be83ff023200a49a3821f0f9e0d8a340c55b07fe15ac2c484890d0200a434c8a04843f058410f43ff90f604640148161002615f40e9821f872e0e3446691552a9e22ac10f83fe8d8b4d1c5d6469795be00a2340c0130afa1de449243ff87fe1bdc3ce42c9866a0a0c16446439582483c571463996ea3182310c51d282e2dda2e3cb7f0a3a2e022dcc7c513fa171a281cb87042e2e0222ad417182905562ad85af134e076c18f40ef8b5e))) (q (ReplayFast.packedGroup 6 0x1a842b58115196214a428e82672b56099441589032d26125c8aa88550b1a06e43e38065063e4a9a133ccb10a3a14a42ad86a10ad6045425c85892c6a00361c2915502aa0032098c8cd00ca1db43b585fb0262208414c831f05aa1f32098c26704d204c2006c56b0b1a00340dc4299863e20841698172829b087c658814d053225041c2932d056715ac8aa88cd0b1a5a3c3b684fb0d1226545ca4299843e05344a083850ad60454159849f05860a645e642c393aa0e142ad856b054e56ac415882d22aa1f442c681b9035a17ac0d742b3843e05341c2855b0ad60454ad5882b105a5a4c8aa87d1029e052c2c681b9035e2c844af80c0801b019424b885525a61f1c006414d9962004c0a68b670a3a14a45b48c9316c905361c2856b002605345ff895f01dd05362b58cb1070a0454009851d0a520acc4af814c856714a428e801317ee324c602414d870a156c2b595ab105620b4b4991550fa205340a8858d037206bc0608975192625e214cd5ab04ca20ac4169693104223343ff82eb0eda1bec142421f843e2cfa149d69302a62b642808aa4843f012410f8add04f320343e8882d2c55087e0098ab10a3a14a45598c93155d003e46691550ab604540098aad17ce2d8c4b89393284257944b480d707161a2409c8151018226541328be9063e003a10ed3810ca60f820dfc0c313ad05f60b281a5246d05deb2a839b142a00920afc4fb1ee1048e51f93cb16c90416a5991c681fb158c27584ed09820f7c08240f78332057c0ac8104809301240e280f70346244a079c563034615e40c084bd0a26499c56787651de1012602480f701e603f40bb8489091a068c0918b9282ef071c2ad80fd00262dc464f8b8881fb071c079804901fa2454246848901ee068c62481238af60d343a0847f11f62c8a07ec56501e703cc0e28a3081e701240e281c701e603f408880f702fe27741ce84890532057c1ef87bf076d044652d811914a503f6a54820e81e7071c0e2855b14c2296a024c567002604440e3804901e603f43cf817718ba278c5c240fd824651c40be40f38ab6071407e80f3042e29ea079c55b0ace0e144af8217147251c45284049838e04442b3857d0efe03cc024817d16f2245460c417d8b86251c5b9404981ee13cc0bf839d0ed251c44ee8299021a083c831815f21362d1c7bf81a11e621c8c27c80a900920bb42008fc281e7071c00980f30222159c0e28a7d038a296c4af81c5167a51c451d4177922a4d345d441238ab6170c618894716ad04462b381c5038e0444091817702fa0c842928c5d0b862e1a0bec3890ab6159c19e89192296289c2928ba882ef156c159934702322962091c111034607140e3857b01ee0d342ad83110ac6004c2be817d07261dfc84d8d99043e148c88586f9048219bc09181772806126448d823b052612140df837c82ef1c6408c93ed09223112091c55b0ac6159c15985890912118c23080c30ce628ec52d93b3146104460d181c5038e15ec07b834d0ab60c442b380130afa083c7fb817705ca0444091879f0b8608745b74123947a290c1c283452b9504467fb819d073e068c2bd834d038e0e4c3bf812302220f4424c8ce3089504467fb8111073e068c2bd834d006a0df413b836703261be419a84872baa09e2159d57310f50abe7b8908309f241ca143cf9b224a13e4886421f9b32068c2bd834d09e6064c85a88e1043e2d1ca4f87350c2a121a10fc19920c60bc4798417d834615ec1a681c7073e04447fb950102ee0b943bf83930246087c37c817d2b920cd41ef891b090e57545af827999be1d7a10fd33309da26643b085a507ba19042e7417da7620e7c0d181bd02fa05dc0ce83670dae09dc0918e9d079a1904130419382be0f7c276417b8a4631d20b6c3cd0ec105ae056867682b720343e8887d0a5614fc26d40f782b603dc0e3816b041e0e240b6856902f62dfc9e593c70f9e122424688cd120a31020bdc5690ab624545138a33075612744159545119a12344828b8a82db05ac107838901ee071c2ad815b038a28dc5168a572b56099438d8569105620b46e995450f1e292c4668489059e0e74482940b14b905aea5280f782b603dc0b6816b038e083c1c4855b17722dfc2b482652796115c3e782cf05a2233460a8e390ed505b607b815b02d6071c5bf85690b8652a4627416b81ee056c0e281c714ad03de2ad815b038a0e144be856702d6083c07b891502322ddc1d5817f073a20acb4995451f6e23340a4848d020e5a3c0d08b8b0e1a28542d840f782d6083c1c2815b038a28dc51695ab04ca03dc415882102fe0e743b4880306b505ae0ad801302d624545b3811928e22dda0b5c15b038a004c520811928e2292a0adc1c50ab2056c2b4816b101a1f3c3e888cd10fa3a344f485890a5212244be8905038e31220b5c16b294a083a0b5c569038e004c4be8a3d055e2d8a0adc15b1282083a0adc1c502b6159c266415ba94a25f208cd20f229a329207bca4b050e2a82014c16d10c9004e2ad816b02b6046401482e701ee004c033820f02f6064c2a096f683270b9c009806701da083c014811902b605ec07b857d0efe5bdc37e8db5297e19b20bdc5670b0e221c3d095ab159905ae1738013041e3b340adc1cd05ce004c076802901ee083c0ad88bb0325056e173801300ce056c28e8029041e2b720adc2e70026) (q (ReplayFast.packedGroup 6 0x21f20eed3c91489076e0e6800c837315642b5880d0fa221f434f8588835f15ac4d78586832b4f345f140b9aa9e02e2060c38703d203020bdc569123105de2b38525196904c633a852b0a5e318a077cab903d22a42074c5231d4103360f0817681830cfc8e740398e822614694400d80923b340668039001a03a40778adf0182031c0908c5881df037c07740fb98a6056c63040ef802650843ee87d117e2039e4068c52819b00e462f855b0072003406f80e901ce03342578a5a81cf03a4024800d0072039c2ad80df011e065462440e9809200e456640e780262b3406f856b17e2314ca23880c819b28ac2488d0c8183127c435408f893e03e407f886b03aa0f4426091c6807301242be81d3070a003406f967700922a7c024803901ce0e142ad80cd15be023c2b48ad5018240c2066c0cd0fbd039e0098ab8819b1f444068adc818f05e44ee4039870a0034024810300722a744ef8a928073040c2ad8049002656ac415882d119a1f44b4880c300720a4c490866d035e2f6201ccab518661532006c0490afa00340e9400f82b629fa006c039001e00342ad80c715be0c7462c40c7809200340078039159a05ac624816b15be12d42ad8c590a46239c09088f310f61a2458e85d7295e120a01cc00f096a003401c80cd018e02b41e894031236577c22180d1039612fc07d40c795be0e142ad84b501ce51cc750969101860eec07480ef018e2e8a077c013180d03a62b5852301de03a4063834915e503a60098bfa81cf2b7c5e98bc70a4632c2066c049001a003c0478adf0ad2374c56a80c18a462b8a047c4b5015a0f44a76969302922c8c4f595cc8073003c0068aff096a57644f2869912ce152c24180fb2435003e07480c1011e003c08a80390262317a01cc56b0ab6161c43e87d1002625245b18b5713ae4cdc01c8359051a039c0664131822a023c080c56b0ab6161c10280ae81830304074c08f001e00341bd8c590a46048462480ad07a212c407440cb8a46505c60940af90f64554af2887d0fa2156c1c5896901ae032c05740c1801e023c2ad856b0b0e21f43e8887b054e0454009810101822d8a080c87d0fa221ec8aa855b054e04541c5896901ae00e4af280af827202ba060c38913ae4cdc0a7814b015f45540ee87b4811f02bc007c00d167e023c00783850ab651ccb4880c3280605ea007c00d167e04c4007808f0026158c0608101037208741e884b101a2118a0dcc0c1056204065e880c7180903062918c0f093e030405683d12806246c22180d102023f7407d40c1818e2f12047c00f02622cfc00680c1070a15ac0ed81b90962023c4af8b5c83730e142b589290371076e1c2856b0a4606e405683d10962110ca0183f501a20efc26080fa8373257c5ac40c1801a04c41c2856b12be0302077c38501dd05ee01a8b8f0a46228c5cf415582aa32342978c6882ab14940bd40efa90a13ec3f8400f854e04c459f800d01820dec5d1849f0182004c2918b7102aa2e4c05683d12806110c0078b7a81d303a4a0140c1870a156c2b1856b0996045407795ab2d2620ac416814f029645543e887ff0b1a06e4b4880c103b6075c142421d815a0f4425895cf08860fe40ea41afab5620ac55f8aaa82630124575800d009204c40a6c049153d04c62ad95ab105a1f44b4880c314c2500c2458ad481f757341fa81d481d3110c007c3f514990036006800f18a5016610e83ba801f003c0068059015e14a428e8013096a03a440687d1031e3162074c0fb17c9003e0068059015e15ac2ad80130b0e21f43e8800f17ce2dfc4eb80c3096a0eec5938a2113c1003e00680af0ad6156c2c3887d0fa2203400680af0ad6156c2c3887d0fa221ec024800e815f0124566405980b200340248c53015e14a428e80e9026231546498c44826315ac2ad801302621f3c3e888cd10fa16240a68c930f0905366198bba82631a4440680fb99262fa2074cac319262b1a057c55b002603a40578c4f040a2ee2057c56b0b0e21f43e88013101a2fb4102854c80b300342ad804900262bfc07d8131158a2f9c627849f029a31040568c93189659ac22a80af040601643e78183a2aa233447495e480b3275c99b80c3029206840c1817900b10536291848b18962ce4450413181f6003402480130a521474098849f029a324c62c414d8d22184c62141319586283c56340fb854e00342ad81150092004c074856b0b0e21ec43e91550fa203ec5f389ab16fe275c99b80cb02961ed207dc00d0ab6004c02480e90ad6161c43e87d110f645541538115101a2d8c4b8896901f6035a074cac519521f442b4887d13d1003610f814d0ab60e1400680e912823a84a3981af0956030c1dd8af506920ea4159882a81d30e142ad801316ce3a84294851d0a5612ac5b28b6906f22dba006c26719620034063c131070a156c2b595ab28e620acb4981af22aa23340ee814f0296031c2c681b90ed613ec07489f5254d00364a08cb1001a58d425a856b22aa23342c6876d0ed613ec34492ff179104c638d8154801b12d41c2855b022a0a6400687cf105606bc333919f01860eec5a1400d854e0e142ad86a10ad64554466858d0ed613ec098919f0a5e20cc0069684826315ac8aa81b90b1a0a9c350813085330a9c0aa8385185a25944b18349168905561c28ca502aa20aa134c3492c85099e0098c03070a) (ReplayFast.packedGroup 6 0x5540ad8017001a0364a0180fa82b70e242b58017015a0d2ca4281671a425a4a099c1cd002e00342be877d15f6019c09941558ab605540e28ab90f4e019a0aac01702b607140aa83d915b905562ad8155042e2b1a0aac3890ab605dc57141338402293a013c1c5156d005e0e6802718f2087c0138133038a00d42ad8ad5042e005c61386ed279a310c471966e802f00340e28ad504e200d41cd871723c254f406a882b044e089400b932717f6467c3c24133839a009c10f8c77189215a4098c38512be2f1a013c1cd004d03562b4855b166d02e62b4855b0171009e2b4800d004e0a9c10f855b022a04c4099848b0b1221ec43e888722aa1f443d08155299247840ca91771182233400691551156478462b83d709e246c462880d5101a2fba0cad5e50ab6306c4cd890a82ab156c0e296e1159504ce00681c50ad200d42ad8c5d15d20e14099858702aa238c1fb413390f620d48f08c3a826315a40068027038a087c2ad852f0262122c099858310f6221c46687a103b606ac8f09377032a30d406a85aa8357156c0ee41318a5e15a400681c50ab64f342c3887b15d6478461e4027839a087c2ad8027038a04c45df81ab18b904c62b480350ab60e1413381310a9a257c75081550bc20fda098c385006a156c0fa848b12823a840988c82804f15a42ad852f004e15341028dd318bd009e297855b0ad2161c44387a1233e317c0138bc084cf2ba4565895f1551087e0d7800c83eb0e242ad86ee83bb2c4c9f68ae30e1a2ae461b845883b714bc00681c50ab6467c0ed91e11599076e8cf863880b30e6c267938103ea01620d7c683111204120d6c04912c1053e26289c2829b040c0f28271072203640a68d3d22fe04d419a80ad0dea16920a6c10304e2036424f917f272d052e24e8740828b0e243e9400f8af6003a091c3811275041625a8952820319fc1f340ef949e288204dc4f30135019e173806681db051437540d781a609ca067c2e701d9012606788f8805f012c218916f09ba01dc0ef910a801f068c470400d801e076c006868712f90036024856b001a156c007802f00262e4ca0180c316e2275c3e787d10306477a062c3d1266e275c0a480c302024ccc2f18104809301240178a9e815f208c4eb400d83b6003c20180351266239c43d88cd001a00bc057400d880600d40ed800d001e00bc2f0897d0a4603145188bab091a12741ed40c5805e003c024800d03b6100c01a85e112fa148c473887d153e1f4443d9155275a156c0098a3116e225645bd880107124cdc4eb83951ec223cc0a7814b018a0b3c345814c815f4ddc5d6402f83b603bc1c5855b01ae003c0178013015e2c8c33f8101029206bc09181ac82034cccae684bf0e05035e006802f015e2d3438680ef0ab6003c93d93ed11a212243e8960901ad02be00780ef005e076c2b5810127964f243e793bd015d04062ad8a7d02022424a01897d0186060c3e788d8826317840aa402f805e03bc0ed800f0ad6299c2e193cb279231dc091c7cf15be02be0c1897c805f00bc05780ef0ad626c42ad81db001e29fc10b818e805f02bc077856b0ab6003c00680130ee600bc09186530ebe234c3868617079a33bc24494c6824703bc2b589b10026076c007800d148a02bc3b98a252bba07a44b7900314a6148c144897c815f03bc2b589b101de156c2b581db14fa2c242c4887b119a012412d80ae81df048c0ee801301de195405882611dbe534a077c0ef0e6e07740ed800f0092284c2b493c915be0b244be40ef8026003caee81dd001a0124576877301dd048e09881db03ba003c0248123141615a456f89f12791048e02481db14261234091413183b60124098800d03ba087c0ed800f0092004c3b986530ebe1d849428cd111a6185c0168cef0912048a10fc1db0092087c098ca1102622b4a10fc0130092003400781dd0ee65774077c0ef1fa5063e56f897c8247156c09193cb142504c62468922801f04c40078b9c829b4554a10826f104104c6007813103b6063c0a685290a3a25f440687cf08462e4a0a6c14d031d06e628e814c831f004c5b8414d8712087a098c00f0299048e3e8887d2989003e00781db00922b74091856b27964f1c9e487cf0fa212240c1818f12f9048e0ed8a6f001f076c091813104ce003c14980490532056c0dc83628533056c57642938092004c55c8c110ad614ac357400f802604c40ed800e84cf076c09882670026003a098c1230262076c14988f512f90a4e0098049001a076c0918131169a1c341748a13148a1f54406400f801e2912098c1db02460774098856b0ab24ee49e487cf0a3a108c4be41318026076c09181dd02622912133c2e912f9077602481db14260124496413182621474539880d0373108c3e74131870e087a091c1230092004c0ee85290a5614745698bf9037204c20eec04904ce077442e8ad483bb099c2ac81dc84cf048c0ed804900260e2c133821f1489099e0078a06843f15640a981ae83bb12342b7412380920774294851d001a076c009821f0ee625f456a81231972455446695e524f6059c386875b0ebe191438486d525e1048e00989510245087e294851d043e25f456a8a670ad61aec406421f97ee28fc2ec8aae83bb15640ed80490716077440681530fa206bc43e8ad517ea284a0eec013043e15ac0ee421f939e281a10ece8d2c16))))) (q (q (q (ReplayFast.packedGroup 6 0xa400689a1004e0384292800d000a033c53f8c9901c2159c2ad8027128e12441168589235e0312067c02702d2038205cc71909224fb2033c7cf037d009e00b80b900ce00a400680e1000a09c466b887b119a009c1cb954f019d009e0708cd710f62334907855b10fa1f444eb80c3110e1e842b3800d0052044460e8dd7233e251c013876d0e1a30fc61e86531af61a243ae8e2d0c01019e0338029073600340708271071e156c66b887d0fa2275c0618eef1a7a1e4c0a382271a6d02e62ad80b90ad2161c43d887d119a1f44070880d01e102e62ad85690b0e21f43e8880d071200a400680b901c605ec47983490d121bc45a240b980520034138839b0172071c56e40e38ab615a42c3887d0fa2039a067c1c70c85019e014857d28e900a60678067005215ec0d180e30019033e0708029019e083c10e8bce80cf019c07d80cf0266251c5ec4133819e2f0207dc0cf002e28ea070c0170265003e230891b07be003a067c067019e04540068005065600a42bd8569041e03841c0895f2c564d34415882d106623343e888290eda307c746868901f6127476487b7029a04344a68fe481f700a41078c8518ee156c05740e1822a003419580290af6083c0d180fb093a1a0c10e80e118a503ee2ad8c3118bd038e24e868301c3052c48d8a551d92003e01a800e819f005c006832b005215ec2b4820f034603841c0895f14fa1274067868314aa04440a580c70421038600b8a5a819f005c006832b043a29ba033c1c70053005c0068005065600a40338a1301c2033c0068683065615f424e891b15aa123429196c5224d03862b380cf02aa5be443d88cd0c8626346e98acc819f156c3d3402980ce003419580cf0052505c5db855b0b5e085c5e0898d17b500a6067800d065600a40338b4922aa1f8c43d88d7183e505c9bb800d0d0603845918c270b5e263462440e1923631e206bc6831235033e033855b001a0cac10b94170afa29fc529898d03a500a60148bcf026606e42a640298052156c0338937019e156c3d1848d01ca4d3c386800d0656085c6338c870b5e2d3462940cf8a3a04ca014ca6f00ce00342ad856b0656033c014851d14a626346e98a5a819f085ca0b856b14a203ec0a7828d1bae290c0b3870d07c6374c52c406780ce2bac06780670ab630c455540cf9426019e07080130722033c03380d701c62d248aa87e310f6235c60f941726ee065464c832705fa0b6459441959692455443d81aa81c729f406bc0e1019e274c06780130ad6038c0b093790d1a235c92287e302ce508474480df01ae156c3ca848b034216c453340e380ce033c2b5937911ae20a47468a6e81c306dc5ec8133032a06dc2ad84910a9a15ac2c493ed1a1a228443d887d01c6038434591552bca13f4412844d0fa20e2499b8b210f2d06de2ad81951692548c3ee87a3091a06dc60784890fa231dc0df902c836f2d24a91915510f6003419581ab9d1a32120caca3b148a04cc53e825b11a2235c3e888291d1a29bc2ad879513ae208c584417787220f3c2e982d91fbe4df40ff415b8b5e29120a7ca6d06361f44323414d87020eac41988291d1a307c6438c7907020eac41687d105ce156c062414784e20e3c8d48eef1a7104ce195800c820b0aec36540fb89e615f439740e98c1a0ce2065c7610ebe234ca95952924564f4c0d040adaa561d7a04dcedf093a118468f846280b30d849444011aaa209644cb820b0022474200bc1cd002e00342be809b04e202b40818059028d026e04d8017001a02b40248105019600542ad8bc118be5bec10240cb801a005c08280ad0136156c5e08c531892317c2948204815b003406c809b01f6005c49080350bc2127c082856b0ab602b407485890b0e032c621848b18a902b62ad8785015904c68aa88cd0bae508444f939281d321ec8aa8681036d02b62b585891a1a228443d80df0d1223942eb409b802e00342be809b0206016407480d9093e04d43bf80ab014602b40a685a522de056c342846481d3003400b814f013703ec099809a802b00543f2409b81d203ec09883850ab624a4750969318ce54cc0a9809b17f504c607d800d002e041407483850ab631dc5518c8481d3003400b810501b203ec2b5940306f6240c074848b026103a61c2855b18ee03a4647410581b21a0ca87810482b707ac127870882ab2b747468ae281f7003400b80fb00b2040c138857d02aa051e06c849f0efe04d40a680ab013a028c056819d033e169463d916f258a118c14d8545028d0556006801701f6053e02c81030afa036424f8563280604d43bf8ebb0156027405185a518f61bcc063881680b3040c13884ab27561a6402c40fb838a2b340e280fb0ad22b740a784cd00cd053e56e89411571041624f80d9020a1a0c056865111da2a0a07dc00d01b23bbc0e29403160206bc07d856715c503ee56a8aeb091621da013c385110e1e8465283a906922c9200bc00d004e005c05684a50206243a013c1cd01f631840a781cd01f6003400b81c51596009c17380670136159c6e98ad701b2500a013c0fb002e071456583850ab6009c1d59693105a054c3e88adb2d22030c490414f802e04ce056838507565a4c4158149148d03ee0e680fa802b00540a740fb8266005c2ad815501f6153457d806702b62fb45f4820507b214ac5f3415b870a15ac4af8c0e81f7) (q (ReplayFast.packedGroup 6 0x6942a78553034e009455d807d0a2504ce4c680ee81f70e3ca6740d9870a032440381fe814700a4a0c80fd01de0e141d5882b119a4ddc4be8b010265023e1c2948702fd01ee0fe83bc8093072c535403d8bbe179436740158cc208548524013809201ec051868f007a0b8c0098abb033e4e72009c04900f600f406c8015035e028c05580130b5a0824047809d0b6a127c200815c811f1a3c04e80ab0b6a16b432e80a30a86597495e80c7108205c40df403d802a036424f803d19fa528c047403d809201ec34780ab0146005400980d90b52082407d965d257a0564260803d06c2552207dc07b0146027400a849f0092151407d817925b604ac8e64179893e01ec2a1815d8256120207dc3fb0a36183caa3407b802a004c06c849f026a073408180fb0aee01ec047817902b9023e06c8eef093e287c67e808e82f3127c2d4867b0e420fec384808f2a8e262c3ae415d835e1e0c1bd808c811f0364175846480f7004c06c81cd01f615dc00a81af1dde0d3403d8783011901ee009849f01b2073409a810301f61d8c77784c3253e16d42bb8015035e012438e85111a0211ec0c38abb00f6330c0849411202a06fa00ac013009200540e6809b0299004e06c849f0722057413a82fd061e004c23282e50d0a112ca768cfd05ba196a009c04901b206b424f830f011e0bf40e680ff020605741c88eef038a0f541e9890d004a0c14003885902f2004ca3c83a1072252744958ce30d7d004e02480d9035a03fc18783d5004a0e4424f815d121a073442c8179061200540a6827505ba1b4c16180130efa43ba187c0d9093e05741c8830f0636015caa5431b839a012406c81ad01fe040c24f815d07223bbc4868025060a071498e8889018e0e84148430f893e0bf40e681af0efe41c4728908f083a05ea17ec04901b204ac0d6c49f026a06743478eb72d163a242a2926505f659720aec04902ba055c34781ad02690bae98e934a85bb0b7447f429b8282088204cc0990f52215c14d42e9830e24444bb950717190b9606c8683096a119216dc43d00964af216ac74b0561001600285f085a7001457b42cf800a249a10ac0050429016e002805a8593001458f42c3800a51da159c00529990ac600287f2854f00148dc42a5800a27ca14dc00509290a660028c9485270014299428d800a14d2144c0050a7109ce00289d084df001429d4269800a305a133c0051871096e0028c4c849f00145e5422d800a31fa110c0051901087e0028c8a843b00145724217800a2daa107c00517f908160028bea8403001460441ff800a302a0fac005170507760028ba483b7001458a41c3800a2caa0dfc00516a106e60028b40836f00145a741ab800a124a0cac0051779060e0028bd482ff0014573417b800a31ca0bac38b073105ae15286952a8d05a66928e0109f237720adc75d0ef50556002849b18b5053e02a899e829b00140e78c5a82971d8c3b2802c82671df4046411f800a2f5a088ccd5263903ee002809b18b503be0028c5a8137001404d81cf1816322c1c0856d038a2b9c4af811117ae258c418834910562d44ad58717174d026e00281cf0136302c13c8c80813700140e780fb192a026c0028c0b16a2293c0778269174d026e9c0856302d606bc04d4111800a302c05c808b187103f60028c9681f703ec07e8005039e325a07ec005269a073c64540fb800a073c60540f181e205d439c90df0e864502078c6e110f21ce489a874921c1039e0028ba681c7218408f80e30fae107487f40e388524fe2070c0050e0a0cca06bce3d20aa047474c40d582363b6a066d05720b2414420f800520ae41648288f2110e613548db407ba38601ec8e840c5968a1b9c58c40b9800a57e2057c00514f1025e04b90590e92424204bc7470e8a415a046c0051271019e32995eb11a64a144e340438aea1552014c0050e75009e002808c802f100c04b4013800a30ba006c09f0442584a002c029001a004c013951b008603841c2936d008602bc4a3800d002600a41388017000a009c1cf8067187902be021838501c24db40068013005209c400b8005004e0e7c0338a5280870034009802904e2005c0028027073e019c07080430ab602bc62f80b9183902be00680130052005c0218a5a80cf0e440e1925302fe220471a9578804f003400b80130052010c766400d802e019c014800d01c2156c057838f116a009c10b8c10815f0034033802700522fc40ad951b1571019e033855b004e00a400680af181e12446f990ca80cf009c03380af804e2912033cc0f128e2fc2013c017018a009c014800d01c2019c066838f116a071c2ad85230a3a159c00280d701aa2bac56a84910b1221f43e880ae81ab00a41cb855b04e2505c0c180d52a7a1f3c402822713ae030c0a340d7805232144bf96f8819b009c0628067001a001406640cf8dc203f2066c0e10a4614740068029019a033c08c85af01c6035c613947115a9038e61694712df1033e00696fb01ae3122066c0e10052033408c85af128e2baca388c3c819b156c07085670052317c248858910f623340c1920f159a51c460e406781c2148c28e80cd038e156c291851d14de299c509818300ce500a066c00d01c200a45378a670222246ca0186850cfa036c06980cc818b038c01380e10a4a148c2ad80cf18f203143e78183038e2bb2071c57d0efa) (ReplayFast.packedGroup 6 0x15d40918c77167605ea07dc11902822fec0a28ad50ae20e146388bc7028e31e437680fa828f048c63b8141028a2b542b8838518e22f1c08c8bfb021e05ec0f28c27282e25f4ac388c4828b068c0918c77006a05ec2b08683070a0eac415882d119a1f446a480430186036cb48853d0aba1db463386890982084208cc14502322b520a2c141070215c46388bc704e20514613839b2a9e329a0a2c10f02f60cf44c78ca505ae25f44158cad18cd05060878a66827b126c0d78467035a481a091cd5d10562334091810f02f62b541dc8bc72a3a0642091c385193a05ea08cc1c902f5043e0e7817a81f7309c1cd8035290205da07bc54528d503b607689f881e74c7418640cf8d920a62065c9bf047e2272056c1cd015a033c06581c702fe07fc13883952a9e1f3ca9e8225044e20340a3822101b6031c1418c7a8197071c0bf80f701961dcc06781cd015e047c07280f3292d03de0e680af0532548c08f40f3a69e1f740ff87d1101a03f4387818f0441033e0e680288197081402d86a1071e212402740c1897a17844e0873c815b02bc044c04f0d42016a033c0671822340c13c8c8680cf0744002404f8246045414c804f0112019c01481fe80cf019c07780fd04ce0d0411080ad02fe068c9a688ef043d02b603380fd1116099a044c267038e05fc02782990246019c07e87110ae21dac46b87e30112023ea4b811e81130e5c013881303fd019e03381c700ce009c0ff826701de02e41c08089023e3294415882d119a203c3e8880d044203cc10f93410e320aa413e4089804e03bc133806703fe546c0738145044203cc08c821e80cf04540bf81d30ca6009c3b98067011202b43af9285019607e43f3408980ce009c0ff87730ca6099c10f966304421d8437c875f250a032ca4f86c680cf1dcc0138bc300ce1dcc01385711786039c32995eb0ebe4a143868141044258ec8bc94b10f9e1a24466876e809f099c0918299037e013c01381ff067e02240478773072e56e4a0280e6811f099c060802703fe0cfc077808f043e22f414d40c1804e07fc19f82d1073e071c07783810cd220ac41688bd119a203c410880b0442098c079821f0e3209f443a83250d12059c1069195059a039c0e080c101ee033a044c123037e047c159808901f6071c0bf40fb837e047c1598267004e07fc19f95a08113099c01381ff067e0b440778381117a19a4187822110564554407832302ce0224a4b817e81131c34afe8719043d013e091811500520a640918195037e099c07e834703fe0b4438881fb04fe0e3c0448271021e0be4110821304e20e5c1c782a301f6013c77791a904aa3a9ca708290809f489c68f804f2be208242d686631b260df4076813d09dd03ee13880fa842709c4109408983fe07ec1c4819504ce03f438882d1037e0a9408f82b3161e26ec408881504c609ac136880b0ff20224109c1e701f502261c482d1068e473c17a824d04961b9430f808905ed07ee13380fd03fe1c4416881bf01ce0e1c0fd811f04ca26ea0fdc19501fa099c1cb81c702fe07fca8880e6832b06fc13380fd068e1df48314123840a084c3be820501de02bc133829904ba4e0409181fb038a05fc12d94171302087c75b8312824702bc14c825d2702079c329820501de099c05c81ff01de06543f888c10e1a20b43ae880b0dc2048a12ec299040a02bc0778267037e0d0c274811f04ce03bc1c281c5074e05fc41585710556571a109c205015e0a6412e80ef04ce142c10980fc84bb047c0778267038a05fc37680fd04b606fc1a1808f043e0dbca30425b84ce1bb407e80ab0b4e194c8e18a8304ea05ea109c1c50dda05fa102c1cd015d043e07380c3054e0a8203dc10f00f60c1a0fac10503a507ae17282fd05d60c1473340c5818a2d520edc5ad0b6d06e67f08fc883634274352909e808715840214195838a05fa0c8c10512f9062e31e89a88313165caa34181838a00a2086c53d229504160e38105038a072405141058392076c02d81c903025294082839d108a1c945c688a91846041c086846f0ca606240bd8ea5014e038a082c0f30392076c0c081c711ea04140bd80ef031606443aa86bd1a02084a0c8c49d004e02e418e418b838e07240ed8027093a062ca5288f5038a06042bc931d1d4a4af4322875d032254ac0599493273506460d0965f1a8e09749b382c90371062e47a8105006a07240ed8027030215e40d187511a020904b0d85e30425041647a81c903b6009c0c08759294a071c24e810506364a140f581cb0bd2349c0c5831f01720654102826904b60b440d882c9032207d218fc17b063b0c7485d90bd084a42fa18ec31d219a106c86b431d883e1064867431b8af2068c32282e11a02586a082c49d0eb61d8438e83530c8a04120edc1c90387071405741b18712099406488210f9e06c20dcc1c303b60b5c0dc430f870219a44178982860b0bf42078e7285fb0b941758425081a39a2175c429084e1eca172c9f72d5610ac20a910885c713dc27c8fa885bb073c00942478a4212ea0a2c33d05a205142ae824719490b0e14c8c5f0eea32620c4c189297a009214ed0ab2c96429213ad62504ea41d4215907684eb105420b9090842b128442f41fd92360d720d7c49b0ac2532c6b341ad80364b6c35541798e9609ba00cc3cb003205761bb8365012a19cc14e85a282b3))) (q (ReplayFast.packedGroup 6 0xe0c1424111829611f2087c0a12865041e20c80fa81eb4c7408c40d780b602ba06ac71d198902fe01584f909ee3df204cc2e31f3e13fc89a4065a23a444c7c9851709f625f202bc6090c5d008e7b7802b09f641fa004cf8d222213ec88c4007800e015c9268111085a008c2f6861903de002409a808305160efc22f809900ca11dc9514009804600240579207017e0354acb86190bda03540168009015e15d402b8561000e4934088842d0b3202fc011816301060a2c0f387770d6a26946a48043058a0e9406184c701e231ec51c8a59037628ba06ac009015e15d42f680570ac2001c9268111004618640f785bb0cd64f7403281fc817f008c004800700ae4934088842d0bda02fc926861903de020c22f81352b8a02bc01285751a2e131c2c79206817f001c2f68057249a18640f780d5041603d42b08575017e06840be924d0c3207bc0d0857509c502fe00385ed00ae0a2c926811102c6002410d80bf01aa082c07a85610392020c06b40f58012051a06ac0070bda015c926861903de058c08880090516008c10d80bf057e0ae421680830786068407a81c5026a0fc422e80d481eb493404180af0ac2072406bc3f101ab11dcb0b8196819f131c19a40bf885a1b2406785850531026606781ac8047008c2f68057000e493400482c101320adc3388619017e00b2067d087039606c205fc2830206131c02180ae8133008c0038057249a17b430c81ef08b6232403282828047001c02b924d02220fc400385ed00ae0a2c92681630222002406a80990c3207bc04188c9004603e409f80248047001c02b924d0bda0a2c0b181110012035c04c88c908f211ec067867301be10b404181e7015e166407a8023017e041c9c484c90daa1b743ae80f1021e284451c8a592a76268c3468a2f28fa29f207ac51f015d033e00385ed00ae0a2c92681630222002406b80990c32020c46494ab017604a401280cf246902662168403046a18640f7856108b611ec04c40d58012001c02b924d022210b42018163046a17b430c81ef051603540a1847b0322010c22d80998d920a6484380990345035602b924d23860354194922b02ce00240038111085a020c14581e7004a02ec05f8ceb06fe05e476f836d06021d7407880f508ce19cc9bf8a2f1472268c52c41838a0e143468b40f581be158422d80af03ba060c07a8265043a1f840da417981760a44233856101f202ba06bc00700ae49341e8811081ab0af419691c28013001c02b924d01aa3b7c0138043000e015c92685ed0c3207bc0048065828604fa004c0070bda015c926861903de044421680651c46020c0128107000e17b402b924d0c3207bc088842d00ca388c0418025017e170406a8edf004e15842ba82e707a2058c06b8115080608d4145817903322d6c17f83c3057a470c1888ef92c0a11ec078897d06aa206c40f8ed710ae1eb444c81950e1600240d1ce431c8e1a9c7254195835618d48418f9909f644aa0bcc2e701ae001c0d08507271213240cb88cb01e216ec1888355115e206c76b86a110ae22640d58635210903560038057249a04442f6861903de10b40328e23022a0a2c0bc80bf01aa15142a585c10d0619f467e8297074a1b5436e837d0eba18ec051815b01ed05e6926861903de10b47118083004a033c06ac42d1c4611eca3e84790086345c14c81cb210e1c2c08e8e4680cb045402b924d0c32020c2f6800700ca02ec012845d287e2324067c4c708f627ea032c00700ae4934088842d0806058c11a85ed0c3207bc145808501aa07043a58195000e015c926811107a2001c02b924d022210b477081791ee201942f6861903de390c067816301aa021414581c10e96100c11a92a3034618d444c889b23d21eb414492d909e613ec793938b2119068e0038057249a044421681630bda18640f7817908be0a2c0e086a103961e040d19311004e0a2c08a924d000e037405e81a103a20bfc18183c3057e056c19791c28347015c92680070bda18640f78179035d033e02b924d000e17b430c81ef022210b414581c108be15d40678477039506560ca811b0345072e84386a70d52429a0e0cee51c8e046c84241af88ba0454041820b18f60a541478619010606843dc817d0c7608cc8fd41ad8d92481c14c40cf88ee033a0bcc16300ae493400385ed0c3207bc088842d01aa02142018235051605e47218e470e96065622f81951c9105e60b18057249a001c2f6861903de044421680d5010a100c11a828b035a4214770874b00ba066479392d90f561eb48f4889b02f20a2431a84cb09ae13cc22f908b08ba421c23b88ca835b058c02b924d000e17b430c81ef022210b406a8085080608d4145811b1dca1d2c0d1c45f1dce06563548635112e215c0d540d5a0aa035471e4191828623220c7c06f27f9038e071844b01f505ee82c90550d4e41720bbc9771719051e00980ae828b19fc0e5814b2c51050622481eb01f5048e01e92bc823311141da80fa821f0ebc1d8837c821b009c0ff81bf03d202b407340fb821a03ec624410d83a205ea07dc10f14ce03ec5c9917d075620ac4668119021a1daa08cc12318ee05045e3869902f6129c087811918f203ec8be83ab105623349bb897d22aa1c44613962f15aa1f64a104141821e046463c8a6701f645f41d5882b119a4ddc4be9155292e041456a411982f6) (q (ReplayFast.packedGroup 6 0x38cc01982a680bb216c3d680cb00d238cc7e381970c3a005c02e8eb9036e018c7e141b7885a11ec14240cb80d238cc7e381971f82032c0db80370b9a46848cd8232836f01a427240cb8c3a01a40718e331f8e065c22385f304dd01a6065806908623f0c21e8fc90bee063c7e38fbf0e9606da096c6a905a501a67e38069019604b421b8288825b01a47e180cb025a11040de8fc70bfa18147e68fad04a63efc3a48fcf266a3f4a10cc4d5054d06f67e1821b109647a47e0818f01963f1c0de84d504a901a67e0818f01963f1c10c8fc300d206de10d81b71095086e0c7821b019501a6065812d1f8208642208fc30c0a3eb4129819d04ea574c0344219819610dc7e48fc7033e3c1c16a8fbe836f47a412641ab844e468c12541138e6e044a0c7cfbf025a13cc0348fc501963f1c0c78fc3086e10c423d8fc91f823f340dc874b0b9a17cc12e88970337215c0d5418f836e3f1a096c0cb1f8e10fc21a843b1f923f0c7e08fbf05aa3c1c0968fc7019610fc7e48fbf0e9610ec7e084351f8617dc16a8f0703363d2c126806d052904b67e384f903363d2a065cfc701963f0c0da8fc5093a3efc7e380cb1f86072c7e481ad1f82177c7e985bf1fa206d47e2804b14be3eb4302806f062e063c9438219046a04b4311874d1d71063e7e380cb1f86072c7e481ad1f82177c7e985bf1fa213dc0da8fc50096297c7d68605031d032e1488fc509360a447e2846d1f9a01dc7e382a31a6a032c200846f09e6041475c82971f9233747e09499132a2c0c14c80af1fa64c647e78fbf09a617543a48273045a2b743aa80e51fa2093c2fd86d10d160b1c428895710e24b8a14bc2911f8a11b47e68fc704123f042288fcb0d46127414c40cb85223f142368fcd1f8e182c30a86191f923f447d68209033a1cfc7e08f4b08a23f2c2e486a301963efa148cfc7054634d408381911f8233747e441139f8e044c144cf4f1f910a167e281b90355044e7e381e5022610dc7e181b789f206747a541139f8e044c0d4c2891fa1044e7e3811309e63efc3a4828482273f1c0f28fc90e7e3f440db8fc71f923d3c7e381131e9613d47e48e33032e3efc0e7826103a206841248a23165e05240e48385151e06a42508fc48353047408d9447035106de7e38fc91e9e3f1c0898f4b09f23f0c7e481b708623f0415881bd833e3c1a089cfc9037a044c1458291036f38cc7e48fbf04c209240db42918162474c0b881b682273f2408981bd9f8e143c0e58fc282273f24145819d1c66084c7e184a101c63f140408fc91f7e073c130824923a6288c08e811b1d163ae43fa81bd08f648d405d811308be29d2145cf4f1f8d084e7e3821303a50a1631b8fce84273f1c1488213046a0a14150421d8bee1d1414b42139f8e084c7a584f90541084e10e819900c63f1c7838033002e1eac8f482131f9e135c14542138522021c1f2814100c61e948e082a504250aae12682a589e618da10ec21d1f8210e425082a4855303dc01042a59f8e0a8427c8f4b0522021c7e48fbf04c21d2c12491d3036e3eb4152889b0f5a29dc153c1991e0d0a967e3888d1f9e1d447e942a1852208747e08063010e3f1c7df82a108723f2414dc74b05350a867e983e51f8e05042ef87550426212c8f4824d04aa1d2426591bb1f9d0a6e2fb8297849a0a5678582248527093443391c104250a461488fc6843b3f1c10e82919fa20b3c144c7431f7d08761f28087078a111c7e3821d0e6e1d4c7e7827f89a649748d18226843b0f9404383c5088e1824221821d096e00dc0318fc704fe08d43278ccb002e3f3c3d586d323d20a24147c25509960b82144cfc709e613e43988f4b0662590213fc3e5010e0f142238fc71e263f3c269925d107e47a4145421d87ca021c1e28447006e018c7e3821d107220fc42191c123d21ebc91c801701263f4411a860904fe0a2476c8fcf09a60a2e11387491f7d0a261f28087078a111c7e391c124723f4411a844300c61ae47e685fd044a0a1627c8f4b23a632ca13fc65100b508761f28087078a111c7e3925d1f9e087439b8753059e3f4210ec3e5010e0f142238fc724ba3f3c221821d046a098c2ee8fc70cb63c4c2da8fd109ee48e442591e904aa132c380421d9f8e49747e7803700c6005c3d291c124723f447e9821d042617f42798ebe84fb127c0574279839a1e0a13ac5fd0c0a3f347418fac84df11b47e642638d863f4a032c26300c909b6308835084d71b4c38a426384c61fec89d4269834e06942d8409984160264511426389f213dc7d54201a0d641dc0d6909083fb41a40e5906482a7054c0fe820084bb100c316425b880618c212ac4030525093620182888497100c1e442338806475a113c40304dd089620183ec843b100c1f5421b88064712109c40307d1084620186348357100c0d540fb884203ea105c62901f5082620f80fa83fb14b407d41fb891e03ea0fcc41d01f507be20d80fa83d7109c07d41e58a4e03ea0eec41701f5074e20a80fa8397104c07d41c1882203ea0ddc40f01f506d620680fa8363102c07d41af881203ea0d6c40701f5068e20280fa832f10ac07d4195885203ea0c8c42501f5026631280fa801f158c007400981320022065c5f9019505e62518d0682cf052c0f74127824e22e20b1c14d14b504fe28489ee8253177c16d405580aa4af426f8a888233) (ReplayFast.packedGroup 6 0x1dfa029c1a1015e00a40b28ea500a6013423495a32c7603ec0ff416f893a1de2074c66100ba05bc0748658836307ac0da81071cb506a626b91e6831700cc35e85b3031506068638129217105be330805d23250296052816f1bde065c65b416f83d6064465f40a5814a32ea099c1cf033e4dd4185835f12625b8a00ac2d9006a00540c393ff1fbe073c17489312cd20ce200ac0150ae6061c0b084bd09d64d6c9ff802f1d8103661c2814681af035c08382092109035e833819120d5028e8349091022e07bc2379082801f071c0e280a3038e036406b800f02650366a3881c5015e00a407380ef023e03643ef40d7838a035a0a3c56d1a5904de1079179042d02fe0138005129d00ce019805d0b01008e05f8022826b0e040774131a3d6097207cc56108cd017607c86490936017207cc13101f2423a098c1310b2e04d207dc01705de425c72680fb20dd04d62ed85df1d2204c6324864d0ef1047608e90f91cba074c878411d823a03ec0d89106823b39940d68e6c81f3176c2ef84890c9203e4748829881f3193c0fd84890bbe176c07c8e91015d03e60e6864f03f612242ef85db01f202bc0b1846505ba118406180e70aae257207cc4890bbe176c74840a59bd606546ff407b8b2e038a024c0492202449c0fc8e788093012487e81eb1cc5012608380fb1ce100f67ba8f7103223dca019c6b70cc100562b08014806300cc834908303f2391200ac029030e00543928d00802b01ec75b801509560ff401892ff01f21a3c47e93fe806301ec1fe8015095607343be8031030e3adc23d803d06724bcc1df83ba807b0ff41fd84ab1d6e1c9c15d803d009101ee0c38884806322cc00ac01500f602ac24f8031213501ee00a82d90a92151c13c87250efe0f8c3c8838d06da088c03d827b1a1257a498c80a4802b00540bb8278802b05dc00a41198302003c1c280e702fe15c408c8577023a047c4af95ab05322c74415411d823200a41c2839b02060eac415899522aa2334aa782b9115504661c283c1043e15c40148385023e257cad58265053220ac41684ab119a1ffc58e93770a8603f408c86e30261003e08e8181070a07fc0e280af0ed2016c24e8683001e0eacadf8220823b051c0bf8385011f0eac41594c322aa023a08dc1270125018e0a0859700c6046c0e981dd226d046e735911b032e445208bc20103fa06bc104907482273dfc27c908082031dcc251865126de2d343668cef020209aa07ac4e12c2103ae2b9915503c6508206ec287131213ec27b8f88819f01c40a040cb8506010c06786328127117c35e80e281230114a4940639cf239ec0e58e6a80c3097c130921b01e9017e13b827101b9017602d827c806f1fdc4374033806607ac0838e3e8067390c07d9066806339440f5908e802f3f1c0348e3300061cdc00b819703d6074c07d8fc91f8a3f0c7e0860b04c648fa00bc0171f7e01a471980611f5a018c7e1861900be3d2c00187371f8e1d243a18fcf0f0e3f4200bc0031f8e06a40348e3300ba00c40198fc90006044c0348e331f8e10bc7e080371996005c7e787ab23d20a3a018c0331f92182400180691c663f1c11a8fbf0e9208f47e78fd31f5a17743698f130d7a00b4018901125e500ce1458002806301a402e8e32800701a471980331e963efc048826100060c4418a8fad23620172001c0691c663efc0488fc904923f1c0cb80331e96017c0018017093200cc7a580911f923efc3d2916d137e3eb40348e331f8e065c3d591e9049a13e47e1826125e646c412487ad113608440498fc501c61aa40dc8fcb08f61a6c2f2845f026a07847118a22800701a47198fbf01223f241248fc7032e00cc7a5805f000600c401b8e8b1f8202dc27c8fc3085a3f1422f8fcb0d520844449889911361f1c76b87ad02de0d5c1aa93f30702046ca6e40b7a5820932049c0691c663efc0488fc904923f1c0cb80331e96017c7e8888f06320934433886f0f8e1ebc0b98003002d02467df80691c6600cc7a5805f1f8e02447e8888f059e0c647e180b7049a10bc219886710de3f047e2916d0f8e1ebc01b8891198e05cc0498fad1e0e04dc08e811b01063a2c75c804d160d02de7e380691c6602447e882cf1f8607ac07d8fc51f82114c2378e8b1d72045c22984511ace09f2048cfbf00d238cc7e38091046a08f47d680b703a603ec7e18fc1279e4a4a05bc0691c663f1c46181b7085e3f0401b827f1f9e17743698701099606aa048c0691c6601740198f4b019602440348e3300be06f47e340919f8e01a471981eb03a603ec0f98fc51f863f0435c845308de4a4c7e68e8b1d724f3c01880b7022e02447d687a5055a03aa065c06904ae032c0348e3300663d2c02f8fc704263f0c0dec42f1f8200dc13f80171f9e1eac8f482aa836f3f1c0348e3300663d2c02f8fc309f20a4a065c0691c663f1c1518d3503d6074c07d8fc51f863f042278ef1243500ce7e380691c6600cc7e080fb006e06ac10c8fc6806700cc7e480691c663f1c1518d35019607ac0e98fc51f8611bc040846b08da1f0c2838d1a819700cc7e480691c6610bc02ec2131f8500ce0348e330456032c44d803300b9032e06581b700d238cc7e3819707a218741518d352a5a08442e585c91f9e3f2ca2b84510306116c7e288cb08ee06e20dbc0690c3a17e42fa8fad1fa209848e9403380d2)))) (q (q (ReplayFast.packedGroup 6 0x4c141d0416b801e03ca0b3c35510321fa466781ed1e45028e06a814f01464a7a0b2c1ad2211054e01481cb041243c20a7c063034e15520a6c045004d003e02d800f01721dec073405b815e02e40a2814d159a0e141d5882d0d0e1f4456e880d0aba2ae40a7805a829b051400780b90ce6045401a80eb0f9e20ac4568d5d18be548c0fd8bc10d62082c3438b3118a645e45c48095029903ae46693930d1203aa0a7d58719fa1d641fd819d0206181c0a0414d8cfa1a14021895b098633f419a864107f6186a0a2c0af0172033c5098163027b0e141d5804981ee20aa007c0d501d219cc04a8089001e01240ce9637027a4f0c00a8049033a0354390861502d504f6024819d033e19cc06a804b0bca018c04680cd0d7a025409e845f26e6146434180b10a2e2bc40a288370c2e0c2c0b880c52036417c7bd8315013904f609796010c2a059a024c0d50092053409e8141014a053c25e80351a2d053e9b98ea5006a060a0a6c04901aa581435e86b3085e3b1c046414784be001c130404981c61af44048048827b035435e80e8826f04dc0da810720c904de83981ad20cd04d606b9090826741d484181a320d100a601490f921e606ec87f40298052441c0d791208053068c0f79110800b00a400240218042001207cc0f9000904bea3d800482570aa400240eb81d60012065c0cb0009048e09e8004823f23ac0024119a42a0012021c0430009045610a8004821b214c002410592da0012081c63300090406355800481fb2cec00240fb9286001207bc9cb000903ce748800481df481c00240e9a37e0012073cd59000903866b3800481ab15cc00240d18aea0012067c1cf000903363b88004818f1ddc00240b983a20012057c1c9000902b625480048137129c002408f89360012046c5990009022e2cb800481131654002407b8b220012031c56100090186387814680bb1c6461f405b840e2b3400283ab229620ac4e58a9e80a747aca96404f89420012023c5db09cd009e8f280048027018c00240118cc2017432c400d802e220c11b82431c6d001600682050009003e2bb8144800b003c00680af029a05fc2b8801103fe04d4002804f04ce02e4168808b043e004c0739187104e20ac08f88cd02062ed2002c00d015e00440a6800d03fe02bc04d8053000a03f41ec891f04410046070800d015e0534007817f009e099c350877f0026039cad58b3520c5003e0e1800d801a016c03d802701ce07fc0df849d03d20232006c07b004e016c023808f001e1dcc329801119de1b3415a8101001a1a54200816d00c2029c0918116801f003c044805b02f20012007c11512fa003c04493a3023e0394ac580fc80231dcc32986cd0d9e1a6434a8010811f127402d408d8406005a007c05b0d42013c188800e80f702b4023c0ef00b61a840238135009e0c44047800e80a7308c00a4047804e07fa007c17f001e099a014c0bb095900862628020802b001424d8187002a1a4c0028187002a3a948f24015800a061c04680f7002a4d4c1fe87252a8e545c01980ce802b001404680f7008e061c01482d900a6031c48887252816016400a80f3033e01ec3ab893e818f001466680f680a700a40c38053000a0234262802501ee130c2a280471286062c063819f026600548b780590a0a045a063c2d9000a03dc0238187028201ec282805901e5014e00280290e520b6404684c5004a03dc02381d100a615dc0c380b302ee06843bd80c701c600cc29881890a0a0162063c14f261a4c7405d85ff240e576492a4085810a03060cb81911c8502fe723908503d64242014c08d0a8a011c2a8857702fa001407b84c300a6061c05f88a912221c943b881a101661e349d3875d005e1c24918802925fd02fe04684c5004a001407b84c3008e014c0828187017e00cc0748ae125fe20ec0c59539006102fe0238705011a15142a8857702fa13140128005030e267c06980bb17c21aac28280bf00cf03c403340bf8e0a0c440d0809d80d2428484b8f2d0472417a046c1871202027404680ab834e028e0d28024813b3564002408d800a165401a929e808f580c0c38005097a24042af947b018e00d477881a7004a075402381a080a7073c002402981ae028a002c18700a600140fa809d015600a40cf812f0256063434792bf23ea0dac0f8402983ea0dc416f868f01a24dfa002c1cd015a0e541d18053010e15dc0c384f3062202bc014819f000a1cdc64d88a912221c94a05871f0eb224c46808cf700b20dcc1ba806911e20a640fd808d0eba0904b1d80cd08c211a4086846d018608d4a98812506ae1ef440f87d110da04dc406828c811b17443c68253008a5044a59400580a6067c0578029011a02fc38280051e5a054c110408d8052014c0cf80c080a715dc0c38053011a326c15a88a912221c9497581a107fa340428a875b0aa6177469d96b7005223f413d858a811b28d402980d50052023206ac1cd01aa038608c80ee81ab038407780fd069607fa029c0d500a615dc0c380fb097a2404950803503420064271803081f74a840d080af005200c49868005017e422c0f58e4c81ab014c0c38c9b0e4a4bac0d080d500520594752803081ab061c39288a907fa1d644888c9b00a615dc0e6877f270608bc3298a810eba45bc07140538aee061c0b78c9b11521c9497580d508de340402981cd0956) (q (ReplayFast.packedGroup 6 0x31c04d80cf28920144951801b15c2004c28395d9090a351c0059367017e021405b40318136029c0008030814f035405386c101d102de5118a0314321bb450d40a780021ab2025c0a700c603ec02540a780ee00048b881df05f60cec3ae80d1006a1382025c04b015e029c05ac1010206037c344953b15d5029e05780cf03f6040408180df0d1254ec509404b833a0004067897d01ba012c30781028097033c4be804b01b9028e25f86d30e79012e03180cf00960344080810300e20064a498035015e155436c8735014633f489140a380e2018c233812301a624d4399409f81a21994081405d8e1e0172045cae100a2038203ac063011e118200ec0e10086014495e85ad0b520074264407381a20152037c13503de41a2014c0a7005101b609b813280a700d401080af00770114031810108c201c439985db0032032a010c11d036204740108e5f0346399a01bc6070205008608e81c103f243ca000c0cf033e067404f80a301fa04bc09d8021098600dc0378001026210ec2d8800f0076014c7f9903307663ce4564803f062222a411496112225014e04f80a3033a033c07e812f026210ec01085b1001e00ec000806f006e04ec2618129033e13cc0298ac9062222a4b08830b00da3fd47868ff90e9606a2036c06d1e76445c176810c80db1d2c11c82451e7a0bbc58b4053a06a3c5c7d9874b234e47f4126403b9ffe034c07c40018146033c04f80fd0096014c279819f033a028c067809f01fa04bc094803700de000404580750276130c0108517017210ec2d8800f025602d401d90431eca410481c85c900da17dc3548073044a213444d825d068e096a01dc0b720763d9c05e859b0b4217f4823918d21121cdc824824d05e2135c01d40bd827201b4039926d108e212c8f4824d04aa0d141a3892f02a21e2205bc74b0bee0934433886d2382226c112806d1ec63da435485c904b9022e78d8efd1e3a01b414d81ca80eb00040378037033a033c04f80a301fa04ec2618545025e04a4010819f09e60c4400a89110a6e10ec2d8800f016a022c7ef8707017a01d478e8f051e3e0914062408b9ffe034c23340758a6e0c447ef8707016e17dc11c80731e910006037819d019e027c05180fd0276130c2a985170e1a04bc09480210096067c05784f3123a01d456480b32002009418888a9001e02d4b08830b017a03b43a585f7049a219c8e08225000201b409682391f8a3d647ab86a90b96022a096cefb04523c0a076c4f3016e3d14788874905de1fbc55b40b781da3d54802806d02721d2405b40ed85da03b47d3810d8e92135c60040bd817a3e7c7a08ffb01db01b409c810c817b02f47878f43048a0bbc1e340bd8bee01cc7a98fa3007e08a2039c06d01d901be01b80a3033a033c04f80fd025e04a40cf84f300de01cc8128f351f06431486b8ac9027201b42fb8311017901ce0ce80cf013e028c07e802100de16c405a80370276154c09781290a2e0f140cf84f300e606048138f371f0a2474564813900da3f6c188810da54e075c01f89f480e70674067809f014603f401b813b0986154c28b812f033e01cc8108f33123a2b247eb88a92c220c2c864874509ae0bcc6004073833a033c04f80a301fa01bc21d800f006e04ec261812f00e62b2445484f307a61c047b5905f00da0872039c43b1ebe408c814806d025901be01b80a3033a033c04f80fd025e04a400a8ac9204a40840e59026806f0674067809f014603f4097812900e600dc0b2806f036a072c08690e280df059401b860500de01cc0ec819d019e027c05180fd0276151409781290042145c0cf84f3087616c4112800f108e05ac0a98f8482d713cc302806f044a212c8f4824d087604a410e873700de0f4c8dd90e5025a43420a9c0b502523cdc09c8789007e119c0a98fda82cb00dc302806f00e60674067809f014603f40978129033e13cc098822510961f2c8f4824d0e96059418a92a71e55059607e812f02523dd2098c0a3019e027c07e806b8096014a01bc0a3019e027c07e804b006e014ea498100806f04c403980a3033a033c04f80fd025e04a4010819f09e610ec2d8800f006e3e347c7874b0bf208fc2e48053049900de05a843b03b204ec2a2812f025213cc0358315006e3cec09c92a70f921e2401f84671fea054e0698ffe806f1d2c4df8037049904c6067809f014603f4829408b89ae1d14098825480e7033c04f80a301fa06740cf808b00e6431207ec04b00ee10c405940738096035427980fd016601cc03b812922de3e2c79c9111117e444a07ec43107663e2c1658f388117028c025809f033a067c27983e500de1814097812901fa3e0c7cf823f011610ec112800f1f2e21347d0889b0b921aa412d408b9f3e3e0c1f2812f0172005498e916f037612cc1858f970b7a022c3b040fd814606741f2812f02521814037819f09e6415c1f78315041a212c42787cb0fee05cc9728139053d03b609c80bda4c20892053c0a70322054a053c0a7036a041c87a40a782ca43ea04fc09f0147023c0b5409f811e027c053819d001e028c09d80210b82009405d8100814702c403180d5011a00d404f81df19ba02f405380b9014600bc282815a817b02c400a809f014e067c05780b901aa03f404d8687001e00d40b592bd263a077c8b78663061633dc26285c1004a02f406980ed0252) (ReplayFast.packedGroup 6 0x244093810b0076181c4c94033811e02bc067810302020144a2480330282524c03883d30e661a744c980ca8067033c080944900a202bc005810301a2177c30380570cba052c1188043019649d4b248d410991005608080e7011e018c11a81a7034a2644339846700ea0144012801500f201c40058159028225f42ef80570045006e0a583d30069001e11a801b00c6001c019926901f64a4a019c235000e00cc00d91b125e60e6c041808f01a2018c03a84630bb6011c3d88043011a024c02b9593001e28543ab80371076064c06d8a1c806f27b423d8bde8067014c00d4007846a001c00188688043033c07e40078036001c015401b82023a0c081401788860082009c0c11c8a065484140118ea2006cb584005800618745068012800700cc05880cf000a005c2448011000603f401c80af001602d2019c01709120044067800b000225f401b804b007a06d40f2819120ee0cec90d819d006500f600b8489002200dc025800b019e000484881bb20ea0cec90d819d1da600ce4b58339006500de24480d700dd00160578037029a001201bc0cf0172002c07e800112fa00e401b8b2c8073033c07e80170912004401e803904d2360c02581fb013100f6044845b053900e60088017033a033c000897d004600f4848909b0d521a9c03d90930072425201ec011002e0674067800112fa008c089807b007a1aa4353803f09f23de401c8f76807f41e483d80398bca19ac3078110806f0e1454694dd01be0402002c0170912004401b8003000900de00880cf016601dc08b40058002005c2448011033e001482b905120b23c8401b85cd10e61d1476991b320be418c44a8ead02f6096c2f9905c800b0014034802b80ea27340134005833e005c24480a1002200140158f29212241a40208799234d001603195cd09da255425f854b1a4e00942f1800504761212015c19d017200ac01c833912d62c6c09e8a848073079c0cf80b901ce01d4013883701860c2cb1f8b0d13fe2c42015c1e700c6004400b8489088209a4000819d019e067c05c91b101a24bcc188808d00ea009c1cd805f005620dcb1f809d012e059c1858b0d142e2c44268914a8057016419b8a15114a0dd4a9340178022067c0158039009e005a01ed07709f23dd2015c017019e10ec218819d00020abc4be4017811e033c000897d0022420c84281cb20e60cec0ce908d09f600f2008c0cf00c2005c015801100a900ae27992d5033a023c157401789e64b5421f8017033a0aba00bc19d087a0114015843f016213cc96a8023002e192c0ed401780ba008c304800b0cb61cdc26a806301e6118c4e68017007e06aa02ed06509f23db2008c0cf0912002c21e81290bbe012c3439193002225f40ce80228057033c244800b1afe360402e843d0252177c66e804b0d0e464c4be819d00550176067805d00c300044be405d80aa10dc058906920ae002c0ce8f73004604e47898281212d0156244806d00a7000496a4045833e3ca40cf8f23019e041c21b819f000225f40ce8c6e800708d4071844104d20284054819f008a01547908f2b0e9608fc122800300a63c52022c0cf000225f411a9057212211d41228619008a063a02ac0e3033e00e402a905120b200dc4398627033620f202ac0e30142110400080a904d20154835804109aa06ac39b8ed3012e185495c90a080ab08d416a823f048a40347e080538c32011645385e700e900e68419067210a415416a8f26806f414482c82b11e4100ce52881fb187500c690d81010582040a017c70902ae23f4264814e8023182c008401ba716010a00ac0ad01fe0462005c01b006200bc05c800b002a02bc56680d10e1e4d3c06f80e52bb22f02018c02f01723182017c38500620eac017882a806302bc005838500c22bb2017c8cd22aa0344531400b801600a6067897c802b033c017802907ca005432a84a30162038c2b6801b14fe091c1e88a6e805f018c05c8163144a0e1446f80fb14fd00a600a84a3016207da00ac09b003600c4014803701a2002c90d8235019e25f400a80631a923aec07386730cf21a0c35e8095006a097c12c8055074a0bec01782e7099600cc02e80f1033a426401c904b21c245042bf8fa88073064489790d31f3640fc45f8f3e806f00540318d4902061ad4073403385b20584184819d0a6d00c60148033019e01ac0198031028100ce067800b24364a4c07e80a5202a033c07e8033252625f401a8b5503ca03c4374930d00f606841a885b501e900ce28781db00e60682018c037252100a600a8026803b02048b84015803a033c00a8029023201c40194029819e002c00a8031005225f400e8045003645bc95e931d0b5a16a4395819d033e01941858066806300740228015019e00c457080528063007400d800b0072067c0184039803a067400a80cf0016008c4be403380320344582403181461ff200ec00b002a050400d80e70066027a00dc0cd01cd00560058063003603ec00a401b80c6033c00d92db0246039c08d80ee802b02bc067800b00c61a0c06980db01a2041401a8015034a009403b807d014a00cc242401581e6034400e80392215002e06a80a70062018c00080350d0e002c00a805101a62b8468e801307fa009200ac09b001e018c6a4400b8062029c04d811f0d0e000403180af001e005406794431a924c7406a80e9006a))) (q (ReplayFast.packedGroup 5 0x7439e84c1097e0054b3f81008017192c31f93330296002a003c04b0c9618fc0a58007002206740cc93330017002c1ea842f02060404b3f8019008601040a180350991002e325863f0296195c2218081004e01d401580490086050c26485bb001600e400940118052012c325863f0296004400b92d50342009c03a803d009a004c4f6931b01dd005e00f80168023012c2178022800f016c0038517085e03ca003d4b700b6000403a864b0c7e052c21780210021000e047800701ce02240478003033a06642258449010200cc9eb803f07a6006c05580430eca251401d875c8037050c09f84c90daa00da008c3d5009e2aea001c0e70112023c0078003089611240088449028e112a008c1a11d4a00cc014803f00221d8c00d80370dea011a00dc70d01b1004601f83d307ea0fcc00d802d008e0114017942d00221d72017c0d1005d013e068814e809707ec0a24049819e0572023c0d102f9002e00589bc808b03444ce403b81a20e9200cc0cf003100e60058472806b002c93a402580161dea002c00f004a023c01a803b000a00e201ac035001605144e48bd8807700d401d800b17560124ad5403b819e002c01a80f7241a20ac61e88c1282e0cf44be8c0f00021a1c02d81150ece4c4457c8074806b002c57540258016003c09e8ae8801f003c00582c301cd003e05c8acd028a31840aa9523178200ec00080eb022a1f3c073808901a200d400780050d0e038403a8b311a3a314c98e80c315f201442ae81b3004a01fa01dc0cf028a548c5e0897d0242039c044800501ee2cc43dd87cf27aa48349238b8906e603240ba8045029200ec02381fa807705144c3812501be021c0778101007609b40d04025804a31ec05d80f88027034c67e80130049001e0018006808f02c401d404581a20dd44dc4037817200da020c0cb020100fe02788ce807b013c087403b809e4a2a01cc00b16a5004e0d28012806f002c0ad4033809e5812018c103011e018c0738141002e181c35b85df0cba2be457084671316465c01881088043131426180158206023c068848100c6050400b86070bbe005401692f908cd007e067803b004d00560288b0680271d8c2638042801b3a945704009a106057c8464007802602fa002c009046a001400592690042001c80a4009800e08d40158171046a00ac03a800501ce001c30586bd282210dc0064005802a040c08080e7011e018c11a803308ce3aec01380050282280430383d50296032c4c5400581ce033c0478063046a00540198467001e25f40138ebb0206040400380711fd2067401b801f000a002201bc25102d100ce04780af019e040c0808033002e) (q (ReplayFast.packedGroup 2 0x1cdc057800f0746039c0128005011e039c00187550eae001c00484f30002016c0058199030e0614a86800d0cae18fc4208602801b022c03a400b80b6145c97896011a4e10bc0064009800a023c07380030eaa1d5c00380290012023c07380030eae06740cc800b003a00c404780e700061d5c0ce81990016) (ReplayFast.packedGroup 0 0x7380b9004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41428 : (runProg 6 (evenMask 217) (s41428,get4 s41428 0) p41428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h31 h62 h63 h64 h76 h80 h88 h92 h102 h103 h108 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s41428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7550 u108 108),(R u1 Z3 1)⟩,⟨Z927,(R (R Z4724 u62 62) u126 126),Z927,Z927⟩,⟨Z1815,Z5635,Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R Z6632 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3761,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u65 Z129 65)⟩,⟨Z1101,Z5193,Z1101,Z1101⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z5845 u62 62) u126 126),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2773,(R (R Z6889 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z335 103),Z4030,(R (R Z7753 u64 64) u108 108),(R u103 Z335 103)⟩,⟨Z1351,Z5330,Z1351,Z1351⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨(R Z2993 u126 126),(R Z7181 u108 108),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u76 Z545 76),Z4458,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1501 29),Z5458,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2446,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2446,Z2446⟩,⟨(R Z3315 u127 127),(R Z7344 u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7579 u92 92),(R u65 Z27 65)⟩,⟨Z970,Z4795,Z970,Z970⟩,⟨Z1833,Z5667,Z1833,Z1833⟩,⟨Z2642,(R (R Z6719 u24 24) u88 88),Z2642,Z2642⟩⟩,⟨⟨(R u76 Z176 76),Z3811,(R (R Z7675 u24 24) u88 88),(R u76 Z176 76)⟩,⟨(R Z1145 u88 88),Z5223,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2061 103),Z5976,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2840,(R (R Z6976 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4244,(R Z7797 u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,Z5359,Z1380,Z1380⟩,⟨Z2245,(R Z6266 u108 108),Z2245,Z2245⟩,⟨Z3033,(R (R (R Z7227 u24 24) u88 88) u92 92),Z3033,Z3033⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4506 u62 62) u126 126),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1604 u127 127),Z5496,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2496 49),(R Z6500 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,(R Z7378 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R Z7612 u108 108),(R u1 Z44 1)⟩,⟨Z999,Z4831,Z999,Z999⟩,⟨(R Z1865 u108 108),Z5710,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2663,(R (R Z6820 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R Z244 u101 101),Z3860,(R (R Z7696 u64 64) u92 92),(R Z244 u101 101)⟩,⟨Z1193,(R (R Z5256 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u109 Z2116 109),Z6008,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2880,(R Z7088 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4308 u62 62) u126 126),Z7840,(R u65 Z446 65)⟩,⟨Z1417,Z5398,Z1417,Z1417⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6392,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3061,(R Z7272 u108 108),Z3061,Z3061⟩⟩,⟨⟨(R u80 Z759 80),Z4568,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5540 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6544 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R (R Z7502 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R (R (R Z7641 u24 24) u88 88) u92 92),(R u1 Z91 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4863,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z5750 u62 62) u126 126),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2679,Z6842,Z2679,Z2679⟩⟩,⟨⟨Z302,Z3984,(R Z7721 u92 92),Z302⟩,⟨(R u93 Z1293 93),Z5300,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R Z6126 u92 92),Z2179,Z2179⟩,⟨Z2946,(R (R Z7110 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),Z4370,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6426,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7323,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4668 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1757 102),Z5593,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3464,(R Z7520 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3559,(R Z7556 u64 64),(R u1 Z10 1)⟩,⟨Z933,Z4772,Z933,Z933⟩,⟨Z1821,Z5644,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6648 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z147,Z3765,(R (R Z7663 u24 24) u88 88),Z147⟩,⟨(R Z1118 u24 24),Z5202,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2030,Z5854,Z2030,Z2030⟩,⟨Z2787,Z6946,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4042 u62 62) u126 126),Z7770,(R u103 Z342 103)⟩,⟨(R Z1356 u92 92),(R (R Z5338 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2231,Z6240,Z2231,Z2231⟩,⟨(R Z2997 u126 126),(R Z7204 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z550,(R (R Z4464 u62 62) u126 126),Z550,Z550⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5462 u62 62) u126 126),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6476 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3319,Z7362,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7583 u92 92),(R u65 Z31 65)⟩,⟨Z981,Z4801,Z981,Z981⟩,⟨Z1837,Z5689,Z1837,Z1837⟩,⟨Z2647,(R Z6757 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u76 Z182 76),Z3823,(R (R Z7680 u24 24) u88 88),(R u76 Z182 76)⟩,⟨Z1161,Z5232,Z1161,Z1161⟩,⟨(R u103 Z2065 103),(R (R Z5984 u24 24) u88 88),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2852,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z381 80),Z4254,Z7805,(R u80 Z381 80)⟩,⟨Z1400,Z5367,Z1400,Z1400⟩,⟨Z2253,Z6286,Z2253,Z2253⟩,⟨Z3045,(R (R (R Z7231 u24 24) u88 88) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4516,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5503,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6510 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,Z7386,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,Z7620,(R u65 Z64 65)⟩,⟨Z1009,Z4839,Z1009,Z1009⟩,⟨(R Z1869 u108 108),(R (R Z5715 u62 62) u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2667,(R (R Z6824 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u14 Z261 14),Z3868,(R Z7702 u92 92),(R u14 Z261 14)⟩,⟨(R Z1198 u88 88),Z5264,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,Z6024,Z2133,Z2133⟩,⟨(R Z2889 u88 88),(R (R Z7095 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z459,Z4325,Z459,Z459⟩,⟨Z1424,Z5405,Z1424,Z1424⟩,⟨(R u109 Z2317 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3068,Z7307,Z3068,Z3068⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4583 u62 62) u126 126),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1734 u38 38),Z5566,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2523 49),Z6556,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3424,(R (R Z7506 u24 24) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3726,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u1 Z101 1)⟩,⟨(R u29 Z1051 29),Z4883,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5775,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u49 Z2693 49),Z6850,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z317,Z3998,(R (R Z7729 u64 64) u92 92),Z317⟩,⟨Z1309,Z5307,Z1309,Z1309⟩,⟨(R Z2184 u108 108),(R Z6168 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2967 u62 62),(R (R Z7114 u24 24) u88 88),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z524,(R (R Z4413 u62 62) u126 126),Z524,Z524⟩,⟨(R u93 Z1489 93),Z5437,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6444,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7327,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z894,Z4684,Z894,Z894⟩,⟨(R Z1787 u39 39),Z5602,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),(R Z6600 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3489,Z7525,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R (R Z7570 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z957,Z4781,Z957,Z957⟩,⟨Z1825,(R (R Z5650 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z6664,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3774,(R (R (R Z7667 u24 24) u88 88) u108 108),(R Z162 u12 12)⟩,⟨Z1128,(R (R Z5206 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2050,(R (R Z5860 u62 62) u126 126),Z2050,Z2050⟩,⟨(R u103 Z2816 103),(R Z6952 u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4194,(R Z7776 u108 108),(R u103 Z346 103)⟩,⟨Z1360,Z5345,Z1360,Z1360⟩,⟨(R Z2236 u108 108),(R (R Z6248 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3006 63),Z7209,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z556,Z4490,Z556,Z556⟩,⟨(R u93 Z1531 93),Z5470,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2471 80),(R (R Z6484 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3324,Z7366,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z7597,(R u1 Z36 1)⟩,⟨Z986,(R (R Z4811 u62 62) u126 126),Z986,Z986⟩,⟨Z1848,Z5694,Z1848,Z1848⟩,⟨Z2651,(R Z6778 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u76 Z187 76),Z3830,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u76 Z187 76)⟩,⟨(R (R Z1170 u24 24) u31 31),Z5240,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u102 Z2069 102),Z5992,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7054,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z392,Z4270,(R Z7816 u64 64),Z392⟩,⟨Z1406,(R (R Z5371 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2263,Z6350,Z2263,Z2263⟩,⟨Z3049,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4539,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u80 Z1648 80),Z5522,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2510 113),(R Z6526 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,Z7491,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R (R (R Z7633 u24 24) u88 88) u92 92),(R u65 Z68 65)⟩,⟨Z1019,Z4846,Z1019,Z1019⟩,⟨(R u102 Z1962 102),Z5735,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2671,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u102 Z277 102),Z3882,(R Z7709 u92 92),(R u102 Z277 102)⟩,⟨(R u29 Z1255 29),Z5273,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2148,(R (R Z6056 u24 24) u88 88),Z2148,Z2148⟩,⟨(R u49 Z2895 49),(R Z7100 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z477 14),Z4332,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1434 u12 12),(R (R Z5410 u62 62) u126 126),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2323 109),Z6410,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3079,Z7311,Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4653,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u102 Z1749 102),Z5573,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2527 49),(R Z6568 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3452,(R (R Z7510 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4891,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2011 103),Z5780,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2731 u101 101),(R Z6862 u64 64),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z324 u39 39),Z4007,Z7733,(R Z324 u39 39)⟩,⟨Z1323,Z5315,Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z6184,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2972 u62 62),(R Z7122 u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z534 u12 12),Z4425,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3307,(R (R Z7335 u24 24) u88 88),Z3307,Z3307⟩⟩,⟨⟨Z907,(R (R Z4688 u62 62) u126 126),Z907,Z907⟩,⟨(R u103 Z1796 103),(R (R Z5606 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z6608,Z2575,Z2575⟩,⟨Z3498,(R Z7530 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R (R Z7574 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z962,Z4787,Z962,Z962⟩,⟨Z1829,Z5659,Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R Z6700 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3797,(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z166 u12 12)⟩,⟨Z1140,Z5215,Z1140,Z1140⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z5869 u62 62) u126 126),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u103 Z2823 103),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z357,Z4216,Z7785,Z357⟩,⟨Z1370,(R (R Z5350 u62 62) u126 126),Z1370,Z1370⟩,⟨(R Z2240 u108 108),Z6256,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3018 63),Z7219,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4500,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1582 93),Z5490,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u108 108),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3328,Z7371,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7605 u108 108),(R u1 Z40 1)⟩,⟨Z992,Z4823,Z992,Z992⟩,⟨Z1856,(R (R Z5700 u62 62) u126 126),Z1856,Z1856⟩,⟨Z2659,Z6809,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R Z7688 u92 92),(R u1 Z201 1)⟩,⟨Z1187,(R (R Z5245 u62 62) u126 126),Z1187,Z1187⟩,⟨Z2075,Z6000,Z2075,Z2075⟩,⟨Z2872,(R (R Z7083 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z408 1),Z4288,(R (R Z7829 u64 64) u108 108),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),Z5378,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2267 u12 12),(R Z6360 u92 92),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3054,(R Z7258 u108 108),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z4547 u62 62) u126 126),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5535,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6536,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3390,Z7498,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z87,Z3692,(R (R (R Z7637 u24 24) u88 88) u92 92),Z87⟩,⟨(R (R Z1037 u88 88) u92 92),Z4856,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u102 Z1966 102),(R (R Z5741 u62 62) u126 126),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2675,(R (R Z6838 u64 64) u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u102 Z289 102),Z3886,(R (R Z7715 u92 92) u108 108),(R u102 Z289 102)⟩,⟨(R u93 Z1281 93),Z5294,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z7105,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4361 u62 62) u126 126),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1470 29),Z5421,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6418,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3099 u108 108),Z7317,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4664,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,(R (R Z5582 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R Z6576 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R (R Z7515 u92 92) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R (R Z7655 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R (R Z4896 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2021 103),(R (R Z5786 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u102 Z2763 102),(R (R Z6868 u64 64) u108 108),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u103 Z330 103),Z4012,(R Z7741 u108 108),(R u103 Z330 103)⟩,⟨Z1330,Z5322,Z1330,Z1330⟩,⟨Z2198,(R Z6192 u92 92),Z2198,Z2198⟩,⟨Z2986,(R Z7171 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z541 76),Z4445,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),Z5450,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3311 u126 126) u127 127),(R (R Z7339 u24 24) u88 88),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z922,(R (R Z4704 u62 62) u126 126),Z922,Z922⟩,⟨Z1800,Z5614,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z6624,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3512,Z7536,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R (R Z7551 u64 64) u108 108),(R u1 Z5 1)⟩,⟨Z930,Z4768,Z930,Z930⟩,⟨Z1818,(R (R Z5636 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z6636 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3762,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u65 Z130 65)⟩,⟨Z1114,Z5194,Z1114,Z1114⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5847,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u102 Z2776 102),Z6903,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u103 Z336 103),Z4036,(R Z7758 u64 64),(R u103 Z336 103)⟩,⟨Z1353,Z5333,Z1353,Z1353⟩,⟨Z2212,Z6216,Z2212,Z2212⟩,⟨(R Z2994 u126 126),Z7185,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u76 Z546 76),Z4460,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1502 29),Z5459,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),(R (R Z6470 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3316 u126 126),(R (R Z7346 u92 92) u108 108),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7580 u92 92),(R u65 Z28 65)⟩,⟨Z971,Z4796,Z971,Z971⟩,⟨Z1834,Z5668,Z1834,Z1834⟩,⟨Z2644,(R (R Z6736 u24 24) u88 88),Z2644,Z2644⟩⟩,⟨⟨(R u76 Z178 76),Z3813,(R (R Z7676 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1146,Z5224,Z1146,Z1146⟩,⟨(R u103 Z2062 103),Z5978,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2841,(R (R Z6978 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4246 u62 62) u126 126),(R Z7800 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1381 u31 31),Z5360,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2247,(R Z6268 u108 108),Z2247,Z2247⟩,⟨Z3034,(R (R Z7228 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4507 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,(R (R Z5497 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R Z6502 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3341,(R Z7380 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R Z7613 u108 108),(R u1 Z45 1)⟩,⟨Z1003,Z4835,Z1003,Z1003⟩,⟨(R Z1866 u108 108),Z5711,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2664,(R (R Z6821 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z247,Z3861,(R Z7697 u92 92),Z247⟩,⟨(R Z1195 u88 88),Z5258,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z6012,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2883,Z7089,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,Z5400,Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z6396,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3062,(R Z7275 u108 108),Z3062,Z3062⟩⟩,⟨⟨Z776,Z4576,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,(R (R Z7503 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u1 Z92 1)⟩,⟨Z1042,Z4864,Z1042,Z1042⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5768,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2680,(R Z6847 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z305,Z3986,(R (R Z7722 u64 64) u92 92),Z305⟩,⟨(R u93 Z1299 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,(R Z6128 u92 92),Z2180,Z2180⟩,⟨Z2950,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2950,Z2950⟩⟩,⟨⟨Z505,Z4378,Z505,Z505⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6432,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7324,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R (R Z5596 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,(R (R Z7521 u64 64) u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R (R (R Z7567 u24 24) u88 88) u92 92),(R u1 Z11 1)⟩,⟨Z934,Z4774,Z934,Z934⟩,⟨Z1822,(R (R Z5645 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z148,Z3767,(R (R Z7664 u24 24) u88 88),Z148⟩,⟨(R Z1119 u24 24),Z5203,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2047,(R (R Z5855 u62 62) u126 126),Z2047,Z2047⟩,⟨(R u63 Z2789 63),(R (R Z6947 u24 24) u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z343,(R (R Z4043 u62 62) u126 126),Z7772,Z343⟩,⟨(R Z1357 u92 92),Z5340,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2232,Z6242,Z2232,Z2232⟩,⟨(R Z2998 u126 126),Z7205,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z551,Z4470,Z551,Z551⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5466,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6478 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3320,(R Z7363 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R (R Z7587 u64 64) u92 92),(R u65 Z32 65)⟩,⟨Z983,Z4802,Z983,Z983⟩,⟨Z1838,Z5690,Z1838,Z1838⟩,⟨Z2648,Z6766,Z2648,Z2648⟩⟩,⟨⟨(R u76 Z184 76),Z3825,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u76 Z184 76)⟩,⟨Z1164,(R (R Z5233 u62 62) u126 126),Z1164,Z1164⟩,⟨(R u103 Z2066 103),(R Z5986 u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2861 u64 64),(R (R Z6991 u64 64) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 Z384 80),Z4262,Z7806,(R u80 Z384 80)⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨Z2254,Z6288,Z2254,Z2254⟩,⟨(R Z3046 u127 127),(R (R Z7232 u24 24) u88 88),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4525,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z5504 u62 62) u126 126),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6512 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3355,Z7395,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z7621,(R u65 Z65 65)⟩,⟨(R Z1010 u24 24),Z4842,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1870 u108 108),Z5732,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2668,(R (R Z6825 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨(R u14 Z264 14),Z3875,(R (R Z7704 u64 64) u92 92),(R u14 Z264 14)⟩,⟨(R Z1199 u88 88),Z5265,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,(R Z6026 u64 64),Z2136,Z2136⟩,⟨(R Z2890 u88 88),(R Z7096 u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u14 Z465 14),Z4326,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1426,(R (R Z5406 u62 62) u126 126),Z1426,Z1426⟩,⟨(R u109 Z2318 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3072,(R (R Z7308 u24 24) u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4584 u62 62) u126 126),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1735 u38 38),Z5567,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3427,(R (R Z7507 u24 24) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3729,(R (R Z7646 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),Z4885,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2008 103),Z5776,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2708 113),(R Z6855 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,Z4002,(R Z7730 u92 92),Z321⟩,⟨Z1315,(R (R Z5308 u62 62) u126 126),Z1315,Z1315⟩,⟨(R Z2185 u108 108),Z6172,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2968 u62 62),(R (R Z7116 u24 24) u88 88),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z525,(R (R Z4414 u62 62) u126 126),Z525,Z525⟩,⟨(R u93 Z1490 93),Z5438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z6446 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z7332 u24 24) u88 88) u92 92),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z895,(R (R Z4685 u62 62) u126 126),Z895,Z895⟩,⟨(R Z1788 u39 39),Z5603,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),(R Z6602 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,Z7527,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R (R Z7571 u24 24) u88 88) u108 108),(R u65 Z20 65)⟩,⟨Z958,(R (R Z4782 u62 62) u126 126),Z958,Z958⟩,⟨Z1826,Z5653,Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3793,(R (R (R Z7668 u24 24) u88 88) u108 108),(R Z163 u12 12)⟩,⟨Z1131,Z5208,Z1131,Z1131⟩,⟨(R (R Z2051 u38 38) u39 39),Z5863,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2817,Z6953,Z2817,Z2817⟩⟩,⟨⟨Z347,Z4202,(R Z7779 u108 108),Z347⟩,⟨Z1362,Z5346,Z1362,Z1362⟩,⟨(R Z2237 u108 108),(R Z6250 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3011 63),Z7213,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z557,Z4492,Z557,Z557⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R Z5471 u62 62) u126 126),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u80 Z2476 80),(R (R Z6486 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3325,Z7367,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7598 u108 108),(R u1 Z37 1)⟩,⟨Z988,Z4814,Z988,Z988⟩,⟨Z1850,Z5695,Z1850,Z1850⟩,⟨Z2652,(R (R Z6794 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z190,Z3843,(R (R Z7685 u24 24) u88 88),Z190⟩,⟨(R (R Z1172 u24 24) u31 31),Z5241,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u102 Z2070 102),Z5994,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2867,Z7055,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z397 80),Z4274,(R Z7820 u108 108),(R u80 Z397 80)⟩,⟨(R Z1407 u92 92),Z5375,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2264 u12 12),Z6352,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3050 u127 127),(R Z7239 u92 92),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z724,Z4542,Z724,Z724⟩,⟨(R (R Z1654 u88 88) u92 92),Z5526,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2511 113),(R Z6528 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R (R (R Z7634 u24 24) u88 88) u92 92),(R u65 Z69 65)⟩,⟨Z1025,(R (R Z4847 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u102 Z1963 102),(R (R Z5736 u62 62) u126 126),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2672,(R Z6829 u92 92),Z2672,Z2672⟩⟩,⟨⟨(R u102 Z283 102),Z3883,(R Z7710 u92 92),(R u102 Z283 102)⟩,⟨(R u29 Z1260 29),Z5274,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2150,(R Z6058 u92 92),Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z7101,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4350,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1435,(R (R Z5413 u62 62) u126 126),Z1435,Z1435⟩,⟨(R u109 Z2324 109),Z6412,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,(R Z7313 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4656,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u102 Z1750 102),(R (R Z5575 u62 62) u126 126),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2529 49),Z6570,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R (R Z7652 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z4892 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2012 103),(R (R Z5781 u62 62) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2734,(R Z6863 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z325 u39 39),Z4009,(R Z7734 u108 108),(R Z325 u39 39)⟩,⟨Z1327,Z5317,Z1327,Z1327⟩,⟨Z2189,(R (R Z6186 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2975,(R (R Z7127 u64 64) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z536 u12 12),Z4426,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1494 93),Z5443,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3308,(R (R (R Z7336 u24 24) u88 88) u108 108),Z3308,Z3308⟩⟩,⟨⟨Z908,(R (R Z4701 u62 62) u126 126),Z908,Z908⟩,⟨(R u103 Z1797 103),Z5610,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),Z6618,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,(R Z7532 u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3583,(R (R Z7575 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z967,Z4788,Z967,Z967⟩,⟨Z1830,Z5660,Z1830,Z1830⟩,⟨Z2626,(R Z6706 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z167 u12 12),Z3799,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R Z167 u12 12)⟩,⟨(R Z1142 u88 88),Z5216,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5956,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u103 Z2829 103),(R (R Z6972 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z360,Z4232,(R Z7786 u64 64),Z360⟩,⟨Z1374,Z5352,Z1374,Z1374⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨Z3023,(R Z7220 u108 108),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z593 76),Z4501,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1590 93),Z5491,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z6494 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7375,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7606,(R u1 Z41 1)⟩,⟨Z993,(R (R Z4824 u62 62) u126 126),Z993,Z993⟩,⟨Z1857,Z5702,Z1857,Z1857⟩,⟨Z2660,(R Z6817 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R Z7689 u92 92),(R u65 Z221 65)⟩,⟨Z1190,Z5248,Z1190,Z1190⟩,⟨(R u45 Z2084 45),(R Z6002 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2874,(R Z7084 u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z434 65),Z4290,(R Z7830 u108 108),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),Z5379,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2268 u12 12),Z6366,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3055,Z7259,Z3055,Z3055⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),(R (R Z4548 u62 62) u126 126),(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6538,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3392,Z7499,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3694,(R (R (R Z7638 u24 24) u88 88) u92 92),Z88⟩,⟨(R Z1038 u88 88),(R (R Z4857 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1967 102),(R (R Z5745 u62 62) u126 126),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2676,Z6839,Z2676,Z2676⟩⟩,⟨⟨(R u102 Z292 102),Z3915,(R (R Z7716 u92 92) u108 108),(R u102 Z292 102)⟩,⟨(R u93 Z1286 93),Z5295,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z6120,Z2159,Z2159⟩,⟨(R u113 Z2934 113),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,(R (R Z4362 u62 62) u126 126),Z495,Z495⟩,⟨(R u29 Z1477 29),Z5424,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6420,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7318,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4665 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R (R Z5584 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2549 113),Z6578,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R Z7516 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R (R Z7656 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),Z4898,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2022 103),Z5840,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2764,(R Z6873 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z331,Z4024,Z7742,Z331⟩,⟨Z1341,Z5324,Z1341,Z1341⟩,⟨Z2199,Z6196,Z2199,Z2199⟩,⟨Z2987,Z7174,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z542 76),Z4446,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1498 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6462 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3312 u126 126) u127 127),(R (R Z7340 u24 24) u88 88),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z923,(R (R Z4716 u62 62) u126 126),Z923,Z923⟩,⟨(R u103 Z1808 103),(R (R Z5615 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),(R Z6626 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3524,(R Z7546 u108 108),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7554,(R u1 Z8 1)⟩,⟨Z931,Z4770,Z931,Z931⟩,⟨Z1819,Z5639,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6640 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z139,Z3763,(R (R Z7661 u24 24) u88 88),Z139⟩,⟨(R Z1116 u24 24),Z5196,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z5848 u62 62) u126 126),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u102 Z2779 102),Z6918,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z340,Z4038,(R Z7767 u64 64),Z340⟩,⟨(R Z1354 u92 92),Z5335,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2229,Z6224,Z2229,Z2229⟩,⟨(R Z2995 u126 126),Z7202,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4462 u62 62) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5460,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2457 u16 16),(R (R Z6472 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,(R Z7347 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R (R Z7581 u92 92) u108 108),(R u65 Z29 65)⟩,⟨Z979,(R (R Z4797 u62 62) u126 126),Z979,Z979⟩,⟨Z1835,Z5669,Z1835,Z1835⟩,⟨Z2645,Z6742,Z2645,Z2645⟩⟩,⟨⟨Z179,Z3818,(R (R (R Z7677 u24 24) u64 64) u88 88),Z179⟩,⟨(R Z1147 u88 88),Z5228,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2063 103),Z5980,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2843,(R (R Z6979 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4247 u62 62) u126 126),(R Z7801 u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1382 u31 31),(R (R Z5361 u62 62) u126 126),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2248,Z6272,Z2248,Z2248⟩,⟨Z3035,(R (R Z7229 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4508 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5500,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2499 49),(R (R Z6506 u92 92) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3351,(R (R Z7382 u64 64) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R (R Z7617 u64 64) u108 108),(R u65 Z62 65)⟩,⟨Z1004,(R (R Z4836 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1867,Z5713,Z1867,Z1867⟩,⟨Z2665,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u14 Z249 14),Z3864,(R (R Z7698 u92 92) u108 108),(R u14 Z249 14)⟩,⟨(R Z1196 u88 88),Z5261,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z6016,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2887,Z7092,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z452 65),Z4316,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1420,(R (R Z5401 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R Z6398 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3066,Z7280,Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4581 u62 62) u126 126),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1712,Z5547,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R (R Z7504 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R (R Z7643 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z4865,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5770,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u49 Z2682 49),Z6848,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z3988,(R Z7724 u92 92),Z308⟩,⟨Z1304,Z5304,Z1304,Z1304⟩,⟨Z2182,Z6136,Z2182,Z2182⟩,⟨Z2961,(R (R Z7112 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z510 u78 78),Z4382,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),Z5433,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6436,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7325 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4680,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,Z7522,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R (R Z7568 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z936,Z4777,Z936,Z936⟩,⟨Z1823,Z5647,Z1823,Z1823⟩,⟨(R u113 Z2605 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z153,Z3771,(R (R Z7665 u24 24) u88 88),Z153⟩,⟨(R Z1121 u24 24),Z5204,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2048,Z5857,Z2048,Z2048⟩,⟨(R u63 Z2796 63),(R Z6948 u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4044 u62 62) u126 126),Z7774,(R u103 Z344 103)⟩,⟨Z1358,Z5341,Z1358,Z1358⟩,⟨Z2233,Z6244,Z2233,Z2233⟩,⟨Z2999,Z7206,Z2999,Z2999⟩⟩,⟨⟨Z554,Z4474,Z554,Z554⟩,⟨(R u93 Z1527 93),Z5468,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6480 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7589,(R u65 Z34 65)⟩,⟨Z984,Z4806,Z984,Z984⟩,⟨Z1845,(R (R Z5691 u62 62) u126 126),Z1845,Z1845⟩,⟨Z2649,Z6770,Z2649,Z2649⟩⟩,⟨⟨(R u76 Z185 76),Z3826,(R (R Z7682 u24 24) u88 88),(R u76 Z185 76)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨(R u102 Z2067 102),(R Z5988 u92 92),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7039,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z386,Z4266,(R Z7807 u64 64),Z386⟩,⟨Z1403,Z5369,Z1403,Z1403⟩,⟨Z2256,(R Z6290 u64 64),Z2256,Z2256⟩,⟨(R Z3047 u127 127),(R (R Z7235 u24 24) u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4527,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z5506 u62 62) u126 126),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6516 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R (R Z7489 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7622 u64 64),(R u65 Z66 65)⟩,⟨(R Z1011 u24 24),Z4843,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5733,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2669,(R (R Z6826 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R (R Z7705 u92 92) u108 108),(R Z270 u38 38)⟩,⟨Z1200,(R (R Z5266 u62 62) u126 126),Z1200,Z1200⟩,⟨Z2140,(R Z6028 u64 64),Z2140,Z2140⟩,⟨(R Z2891 u88 88),Z7097,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u14 Z466 14),Z4327,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1428,Z5408,Z1428,Z1428⟩,⟨(R u109 Z2320 109),(R Z6406 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3077 u64 64),(R Z7309 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4650,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1736,Z5568,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6564,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3430,(R (R Z7508 u24 24) u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3730,(R (R Z7647 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4886,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2009 103),(R (R Z5777 u62 62) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2714 113),(R Z6856 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4004,(R (R Z7731 u64 64) u92 92),(R Z322 u39 39)⟩,⟨Z1321,(R (R Z5310 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z6180,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2969 u62 62),(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨Z531,(R (R Z4416 u62 62) u126 126),Z531,Z531⟩,⟨(R u93 Z1491 93),Z5439,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6448 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7333 u24 24) u88 88),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z904,(R (R Z4686 u62 62) u126 126),Z904,Z904⟩,⟨Z1789,Z5604,Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z6604 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,Z7528,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R (R Z7572 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z959,Z4785,Z959,Z959⟩,⟨Z1827,Z5656,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z6688 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z164,Z3794,(R (R (R Z7669 u24 24) u88 88) u108 108),Z164⟩,⟨Z1138,Z5211,Z1138,Z1138⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z5864 u62 62) u126 126),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u103 Z2819 103),Z6957,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z353,Z4210,(R (R Z7781 u64 64) u108 108),Z353⟩,⟨Z1368,Z5347,Z1368,Z1368⟩,⟨(R Z2238 u108 108),(R Z6252 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3012 63),(R (R Z7215 u24 24) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z558,Z4494,Z558,Z558⟩,⟨(R u93 Z1580 93),Z5488,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),(R (R Z6488 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3326,Z7368,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z7599,(R u1 Z38 1)⟩,⟨Z989,Z4816,Z989,Z989⟩,⟨Z1851,(R (R Z5696 u62 62) u126 126),Z1851,Z1851⟩,⟨Z2653,(R Z6805 u64 64),Z2653,Z2653⟩⟩,⟨⟨Z194,Z3847,(R (R (R Z7686 u24 24) u64 64) u88 88),Z194⟩,⟨(R (R Z1173 u24 24) u31 31),Z5243,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u102 Z2072 102),Z5996,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2868,(R (R Z7056 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z402 u88 88),Z4276,(R Z7821 u108 108),(R Z402 u88 88)⟩,⟨(R Z1408 u92 92),Z5376,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2265 u12 12),(R (R Z6354 u24 24) u88 88),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3051 u127 127),(R (R Z7241 u92 92) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z4545 u62 62) u126 126),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨Z1659,Z5529,Z1659,Z1659⟩,⟨(R u113 Z2512 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3384,(R Z7494 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R (R (R Z7635 u24 24) u88 88) u92 92),(R u65 Z70 65)⟩,⟨Z1031,Z4849,Z1031,Z1031⟩,⟨(R u102 Z1964 102),Z5739,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2673,(R (R Z6832 u92 92) u108 108),Z2673,Z2673⟩⟩,⟨⟨Z285,Z3884,(R (R Z7711 u64 64) u92 92),Z285⟩,⟨(R u29 Z1261 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2151,(R Z6074 u108 108),Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z7102,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4358,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1437 u12 12),(R (R Z5415 u62 62) u126 126),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6414,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3083,Z7314,Z3083,Z3083⟩⟩,⟨⟨Z830,Z4657,Z830,Z830⟩,⟨(R u102 Z1751 102),Z5578,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2530 49),Z6572,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,(R Z7512 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4894,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2013 103),Z5783,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2757 u38 38),(R Z6866 u108 108),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z328,Z4010,Z7735,Z328⟩,⟨Z1328,Z5320,Z1328,Z1328⟩,⟨Z2196,(R (R Z6188 u24 24) u88 88),Z2196,Z2196⟩,⟨Z2976,(R Z7152 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R Z537 u12 12),Z4429,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1495 93),Z5444,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6456 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3309,(R (R Z7337 u24 24) u88 88),Z3309,Z3309⟩⟩,⟨⟨Z920,(R (R Z4702 u62 62) u126 126),Z920,Z920⟩,⟨(R u103 Z1798 103),Z5611,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2577 49),Z6620,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,Z7533,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R (R Z7576 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z968,Z4789,Z968,Z968⟩,⟨Z1831,(R (R Z5661 u62 62) u126 126),Z1831,Z1831⟩,⟨Z2628,(R Z6708 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z172 76),Z3800,(R (R Z7673 u24 24) u88 88),(R u76 Z172 76)⟩,⟨(R Z1143 u88 88),Z5218,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5964,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u103 Z2832 103),(R (R Z6974 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z366,Z4240,Z7794,Z366⟩,⟨Z1375,Z5353,Z1375,Z1375⟩,⟨Z2243,Z6260,Z2243,Z2243⟩,⟨Z3028,Z7221,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4502,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),(R Z6496 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,(R Z7376 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7609,(R u1 Z42 1)⟩,⟨Z997,Z4827,Z997,Z997⟩,⟨Z1860,(R (R Z5703 u62 62) u126 126),Z1860,Z1860⟩,⟨Z2661,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z226 65),Z3856,(R (R Z7690 u92 92) u108 108),(R u65 Z226 65)⟩,⟨Z1191,Z5252,Z1191,Z1191⟩,⟨(R u109 Z2110 109),(R Z6004 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,Z7085,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),Z4292,(R (R Z7831 u64 64) u108 108),(R u65 Z440 65)⟩,⟨Z1414,(R (R Z5380 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6368,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3056,Z7262,Z3056,Z3056⟩⟩,⟨⟨(R u80 Z755 80),Z4564,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3393,(R Z7500 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R (R (R Z7639 u24 24) u88 88) u92 92),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),Z4861,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1968 102),Z5747,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2677,Z6840,Z2677,Z2677⟩⟩,⟨⟨(R Z294 u78 78),Z3950,(R (R (R Z7717 u64 64) u92 92) u108 108),(R Z294 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R (R Z6122 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u113 Z2939 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4363 u62 62) u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5425,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6422 u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7320 u24 24) u88 88),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4666 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1755 102),Z5588,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R Z7517 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R (R Z7657 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1091,(R (R Z4899 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u103 Z2023 103),(R (R Z5841 u62 62) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u102 Z2770 102),(R Z6882 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z332,Z4026,(R Z7747 u64 64),Z332⟩,⟨Z1342,(R (R Z5325 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2205,Z6200,Z2205,Z2205⟩,⟨Z2988,Z7175,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z543 76),Z4450,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1499 93),Z5454,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R (R Z6464 u24 24) u88 88),Z2435,Z2435⟩,⟨(R (R Z3313 u126 126) u127 127),(R (R Z7341 u24 24) u88 88),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z924,(R (R Z4722 u62 62) u126 126),Z924,Z924⟩,⟨(R u103 Z1809 103),Z5633,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R Z6628 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3527,(R Z7548 u108 108),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7555,(R u1 Z9 1)⟩,⟨Z932,Z4771,Z932,Z932⟩,⟨Z1820,(R (R Z5641 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R Z6644 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z141,Z3764,(R (R Z7662 u24 24) u88 88),Z141⟩,⟨(R Z1117 u24 24),Z5198,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z5850 u62 62) u126 126),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z2782 u126 126),(R (R Z6920 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4041 u62 62) u126 126),(R Z7769 u108 108),(R u103 Z341 103)⟩,⟨(R Z1355 u92 92),Z5337,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2230,Z6228,Z2230,Z2230⟩,⟨Z2996,(R (R Z7203 u24 24) u88 88),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4463 u62 62) u126 126),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1505 29),Z5461,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6474 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R Z7361 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R Z7582 u92 92),(R u65 Z30 65)⟩,⟨Z980,Z4799,Z980,Z980⟩,⟨Z1836,(R (R Z5670 u62 62) u126 126),Z1836,Z1836⟩,⟨Z2646,(R (R Z6752 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u76 Z181 76),Z3820,(R (R Z7678 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1148,Z5229,Z1148,Z1148⟩,⟨(R u103 Z2064 103),(R (R Z5982 u24 24) u88 88),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2846,(R (R Z6980 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z380,(R (R Z4248 u62 62) u126 126),(R (R Z7802 u64 64) u108 108),Z380⟩,⟨(R Z1383 u31 31),Z5366,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2250,Z6284,Z2250,Z2250⟩,⟨Z3041,(R (R Z7230 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4515,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z5501 u62 62) u126 126),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6508 u92 92) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,Z7385,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7619,(R u65 Z63 65)⟩,⟨Z1005,Z4838,Z1005,Z1005⟩,⟨(R Z1868 u108 108),Z5714,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2666,(R (R Z6823 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z255 14),Z3866,(R Z7699 u92 92),(R u14 Z255 14)⟩,⟨(R Z1197 u88 88),Z5262,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),Z6020,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2888 u88 88),Z7093,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨Z1422,Z5404,Z1422,Z1422⟩,⟨(R u109 Z2316 109),(R Z6400 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,(R Z7291 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4582 u62 62) u126 126),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1733 u38 38),(R (R Z5549 u62 62) u126 126),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2522,Z6552,Z2522,Z2522⟩,⟨Z3422,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3725,(R (R Z7644 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),(R (R Z4866 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z5772 u62 62) u126 126),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u49 Z2687 49),(R Z6849 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z314,Z3990,(R (R Z7726 u64 64) u92 92),Z314⟩,⟨Z1307,(R (R Z5305 u62 62) u126 126),Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z6152,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2962,(R (R Z7113 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨Z512,Z4410,Z512,Z512⟩,⟨(R u93 Z1488 93),Z5436,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6442,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7326,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,Z4682,Z883,Z883⟩,⟨(R Z1786 u39 39),Z5601,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6598 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3488,(R Z7524 u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z7569 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z941,Z4780,Z941,Z941⟩,⟨Z1824,(R (R Z5648 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6656,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z160,Z3773,(R (R (R Z7666 u24 24) u64 64) u88 88),Z160⟩,⟨Z1127,Z5205,Z1127,Z1127⟩,⟨Z2049,(R (R Z5858 u62 62) u126 126),Z2049,Z2049⟩,⟨(R Z2810 u39 39),Z6949,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),Z4190,(R Z7775 u64 64),(R u103 Z345 103)⟩,⟨(R Z1359 u92 92),Z5342,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2235,(R (R Z6246 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u63 Z3005 63),(R Z7208 u108 108),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z555,Z4476,Z555,Z555⟩,⟨(R u93 Z1528 93),Z5469,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),(R (R Z6482 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3323,Z7365,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7596 u64 64),Z35⟩,⟨Z985,Z4810,Z985,Z985⟩,⟨Z1847,Z5693,Z1847,Z1847⟩,⟨Z2650,(R Z6772 u108 108),Z2650,Z2650⟩⟩,⟨⟨Z186,Z3829,(R (R Z7683 u24 24) u88 88),Z186⟩,⟨(R (R Z1169 u24 24) u31 31),Z5237,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u102 Z2068 102),Z5990,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7041 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z390 80),Z4269,Z7815,(R u80 Z390 80)⟩,⟨Z1404,Z5370,Z1404,Z1404⟩,⟨Z2259,(R Z6292 u64 64),Z2259,Z2259⟩,⟨(R Z3048 u127 127),(R (R Z7236 u24 24) u88 88),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4531,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u80 Z1642 80),(R (R Z5519 u62 62) u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2509 113),(R Z6524 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R Z7490 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7631 u64 64),(R u65 Z67 65)⟩,⟨Z1018,Z4845,Z1018,Z1018⟩,⟨(R u102 Z1961 102),Z5734,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2670,(R (R Z6827 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z276,Z3881,(R Z7706 u92 92),Z276⟩,⟨Z1254,Z5271,Z1254,Z1254⟩,⟨Z2144,(R (R Z6054 u24 24) u88 88),Z2144,Z2144⟩,⟨(R Z2892 u88 88),Z7099,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u14 Z476 14),Z4330,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1431,Z5409,Z1431,Z1431⟩,⟨(R u109 Z2321 109),(R Z6408 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3078 u64 64),Z7310,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4652,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1737 u38 38),(R (R Z5570 u62 62) u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2526 49),(R Z6566 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,(R (R Z7509 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,(R (R Z7649 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1065,(R (R Z4887 u62 62) u126 126),Z1065,Z1065⟩,⟨(R u103 Z2010 103),Z5779,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2720 113),Z6857,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4006,(R (R Z7732 u64 64) u92 92),(R Z323 u39 39)⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨Z2970,(R (R Z7121 u92 92) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R Z533 u12 12),Z4422,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),Z5440,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7334 u24 24) u88 88),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z906,(R (R Z4687 u62 62) u126 126),Z906,Z906⟩,⟨(R Z1791 u39 39),Z5605,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,Z6606,Z2574,Z2574⟩,⟨Z3496,Z7529,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R (R Z7573 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z960,Z4786,Z960,Z960⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6692,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3795,(R (R (R Z7670 u24 24) u88 88) u108 108),(R Z165 u12 12)⟩,⟨Z1139,Z5212,Z1139,Z1139⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z5866 u62 62) u126 126),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2820,(R (R Z6959 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z354,Z4211,Z7784,Z354⟩,⟨Z1369,Z5349,Z1369,Z1369⟩,⟨(R Z2239 u108 108),Z6254,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3017 63),Z7218,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z564,Z4498,Z564,Z564⟩,⟨(R u93 Z1581 93),Z5489,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2481 80),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3327,(R Z7370 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7604 u64 64),(R u1 Z39 1)⟩,⟨Z991,Z4819,Z991,Z991⟩,⟨Z1854,Z5699,Z1854,Z1854⟩,⟨Z2654,(R (R Z6806 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1186,Z5244,Z1186,Z1186⟩,⟨Z2073,Z5998,Z2073,Z2073⟩,⟨Z2871,Z7082,Z2871,Z2871⟩⟩,⟨⟨Z406,Z4286,(R (R Z7822 u64 64) u108 108),Z406⟩,⟨(R Z1409 u92 92),Z5377,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2266 u12 12),(R (R Z6356 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3052,(R Z7242 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z4546 u62 62) u126 126),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5530 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6534,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R u65 Z71 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4852,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u102 Z1965 102),Z5740,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2674,(R Z6836 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u102 Z286 102),Z3885,(R (R Z7712 u92 92) u108 108),(R u102 Z286 102)⟩,⟨Z1278,Z5292,Z1278,Z1278⟩,⟨Z2152,(R Z6076 u108 108),Z2152,Z2152⟩,⟨(R u113 Z2928 113),Z7103,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4360,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1438 u12 12),Z5420,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2329,Z6416,Z2329,Z2329⟩,⟨Z3089,Z7315,Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4660,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,(R (R Z5579 u62 62) u126 126),Z1752,Z1752⟩,⟨(R u49 Z2531 49),(R Z6574 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,(R Z7513 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R (R Z7654 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4895,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2020 103),(R (R Z5784 u62 62) u126 126),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z6867 u108 108),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z329,Z4011,(R Z7740 u64 64),Z329⟩,⟨Z1329,Z5321,Z1329,Z1329⟩,⟨Z2197,(R Z6190 u92 92),Z2197,Z2197⟩,⟨Z2982,(R (R Z7157 u64 64) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z539 76),Z4430,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1496 93),Z5447,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6458 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3310,(R (R Z7338 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨Z921,(R (R Z4703 u62 62) u126 126),Z921,Z921⟩,⟨Z1799,Z5613,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6622,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z7534,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u65 Z26 65)⟩,⟨Z969,Z4792,Z969,Z969⟩,⟨Z1832,Z5666,Z1832,Z1832⟩,⟨Z2637,(R Z6712 u64 64),Z2637,Z2637⟩⟩,⟨⟨(R u76 Z175 76),Z3810,(R (R Z7674 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R Z1144 u88 88),(R (R Z5220 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5968,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R Z2835 u127 127),(R (R (R Z6975 u24 24) u88 88) u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4242,(R Z7795 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1376,Z5358,Z1376,Z1376⟩,⟨Z2244,Z6262,Z2244,Z2244⟩,⟨Z3029,Z7224,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4504,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1593 93),Z5495,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),(R Z6498 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3337,(R Z7377 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7610,(R u1 Z43 1)⟩,⟨Z998,Z4828,Z998,Z998⟩,⟨Z1863,(R (R Z5705 u62 62) u126 126),Z1863,Z1863⟩,⟨Z2662,(R (R Z6819 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R Z7691 u92 92),(R u65 Z232 65)⟩,⟨Z1192,Z5253,Z1192,Z1192⟩,⟨(R u109 Z2115 109),Z6006,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z7086,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4306 u62 62) u126 126),(R (R Z7832 u64 64) u108 108),(R u65 Z441 65)⟩,⟨Z1415,Z5397,Z1415,Z1415⟩,⟨(R u45 Z2302 45),(R Z6376 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3060,Z7270,Z3060,Z3060⟩⟩,⟨⟨(R u80 Z758 80),Z4565,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5539,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6542 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3395,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R (R (R Z7640 u24 24) u88 88) u92 92),(R u1 Z90 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4862,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z1969 102),(R (R Z5748 u62 62) u126 126),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2678,(R Z6841 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z300,Z3982,(R Z7720 u92 92),Z300⟩,⟨(R u93 Z1292 93),Z5299,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R (R Z6124 u24 24) u88 88),Z2171,Z2171⟩,⟨Z2942,(R (R Z7109 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4364 u62 62) u126 126),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),Z5426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R Z6424 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7321 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4667 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1756 102),Z5592,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,(R Z7519 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R (R Z7658 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z4901 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5844,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u102 Z2772 102),Z6887,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u103 Z333 103),Z4028,(R Z7748 u108 108),(R u103 Z333 103)⟩,⟨Z1350,Z5328,Z1350,Z1350⟩,⟨Z2209,(R Z6208 u108 108),Z2209,Z2209⟩,⟨Z2992,(R (R Z7176 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z544 76),Z4454,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1500,Z5457,Z1500,Z1500⟩,⟨Z2440,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2440,Z2440⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7342 u24 24) u64 64) u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z926,(R (R Z4723 u62 62) u126 126),Z926,Z926⟩,⟨(R u103 Z1810 103),Z5634,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),(R Z6630 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3528,(R Z7549 u108 108),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41428 ok41428)
