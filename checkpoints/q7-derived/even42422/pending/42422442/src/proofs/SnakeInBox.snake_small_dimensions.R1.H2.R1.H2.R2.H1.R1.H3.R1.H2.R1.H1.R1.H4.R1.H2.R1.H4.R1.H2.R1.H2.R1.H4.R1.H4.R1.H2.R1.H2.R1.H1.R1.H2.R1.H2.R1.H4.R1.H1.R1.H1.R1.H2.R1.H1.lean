import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 2080612377) (lf 774702701744472088) (lf 2080612377) (lf 2080612377)) (node (lf 1035937878814244998) (lf 7527136373262611120182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 860261) (lf 9002677718788222386190) (lf 860261) (lf 860261))) (node (node (lf 9740205143286557491204) (lf 3391869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 105557411479580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1107970729880502284) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648378493358686254) (lf 8707800033984021921814) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 79724190736521) (lf 13087653934) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025331) (lf 1135030259721961500) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 1044931880975925296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597337) (lf 8560226100085774745656) (lf 7852597337) (lf 7852597337))) (node (node (lf 84023517546404981246148614) (lf 138548129792028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 112161863598126) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 7674584199774221926408) (lf 1810525) (lf 1810525)) (lf 3211535))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 5436416009) (lf 9298167925027583557696) (lf 5436416009) (lf 5436416009)) (node (lf 7047274567) (lf 9002902898769591320590) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803498022609030) (lf 112163273441356) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318524477583) (lf 14362001436) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632502292552) (lf 698140415546802196) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040730801) (lf 8560181053094384680996) (lf 16040730801) (lf 16040730801))) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1008900880973791262) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1071965573368102982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719069) (lf 1153040265150922822) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 48929945346069) (lf 12214992950) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559221) (lf 116561118134336) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 8707754990291166740488) (lf 16980353229) (lf 16980353229)) (lf 3522847))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 10847144907794593103878) (lf 7527082313574408159256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035209) (lf 698136016694919176) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 7674584206371291693076) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797112474035109892) (lf 954870333587488792) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416622125) (lf 1008905279020367900) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 936833944711200790) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 8560181054193896308774) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 1008913531800387648) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 963870381587218462) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 140751985139800) (lf 6510288921) (lf 6510288921)) (node (lf 17248821441) (lf 9076861048134287851600) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 954858788178526254) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 783720898397323308) (lf 1564855) (lf 1564855)) (node (lf 141302345490649) (lf 1153051256106614792) (lf 141302345490649) (lf 141302345490649)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 1107970729612066824) (lf 5167996941) (lf 5167996941)) (node (lf 59930564993069) (lf 8560262109091584475156) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 25840603750411) (lf 123156241842204) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 1008916274136809500) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854716114) (lf 1107975678689460260) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041812513849524) (lf 1153030368069730352) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087250813074) (lf 900803498022076440) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11511056563710617616408) (lf 116553870327838) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1008925627905540248) (lf 140753998405750) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 1153056760375722092) (lf 3514795) (lf 3514795))) (node (node (lf 237595) (lf 1135019265948090444) (lf 237595) (lf 237595)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 7674674273965792755724) (lf 1925349) (lf 1925349)) (lf 3211577)))) (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 6509813785) (lf 900803493189894168) (lf 6509813785) (lf 6509813785)) (node (lf 5436416071) (lf 1008906378532208694) (lf 5436416071) (lf 5436416071)) (node (lf 958565) (lf 7674584203072756809742) (lf 958565) (lf 958565))) (node (node (lf 1188989885655097348) (lf 3506557) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 26941189349391) (lf 117653515780124) (lf 26941189349391) (lf 26941189349391)) (node (lf 61029271330887) (lf 738675560569667598) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040911023) (lf 9002983967960930648086) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 12886237248) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 12214255646) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1107982275759226928) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338862825560) (lf 1153035866164822072) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118207768879239) (lf 100065222246430) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 105565196386356) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 7305703361494888349704) (lf 6510321693) (lf 6510321693)) (lf 3522835))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 117657945423896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333810761) (lf 9298122893429356281928) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 1153035863346249742) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 89620398440472) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 900814488306286620) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556937) (lf 828747553519894548) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248919761) (lf 8707800041680603316260) (lf 17248919761) (lf 17248919761))) (node (node (lf 5570224147) (lf 918828892922937388) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 1008901980485435422) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 972891879123910736) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060608667254972) (lf 9076861042636729712710) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 31337759301641) (lf 1179726) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091061) (lf 13422411848) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 7969930263337716285448) (lf 6376054863) (lf 6376054863)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 8264952076524132401176) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747592) (lf 747682759421771784) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 7674674278363839266836) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743115) (lf 1597468) (lf 95117487743115) (lf 95117487743115)) (node (lf 167130062790702) (lf 954863182198259740) (lf 167130062790702) (lf 167130062790702)) (node (lf 5973385299) (lf 747687708499165220) (lf 5973385299) (lf 5973385299)) (node (lf 16577880243) (lf 1153035864956862502) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 112161125417036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 918839882200645662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 1108013062084804712) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248821441) (lf 1153056758496673872) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307280507017) (lf 1135006071808557108) (lf 119307280507017) (lf 119307280507017)) (node (lf 11806208975238779568176) (lf 8264952087519248678956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9445746397716005191888) (lf 8707502790911056789516) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 7896125281440327368728) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 698140415009931276) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484331) (lf 9076843000750429503508) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961448981879698046982) (lf 1597470) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308936883) (lf 963882476215304220) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854716052) (lf 936839992360697894) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7986667575) (lf 8781623053369664536624) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 963853892805378072) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 1135023662652096542) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 6051198663690790535176) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227913)) (node (node (lf 1946329101) (lf 83564897206296) (lf 1946329101) (lf 1946329101)) (node (lf 1459221259950292996) (lf 9298023799943902789678) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1925351) (lf 8560181039900245147660) (lf 1925351) (lf 1925351)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 6510092317) (lf 963853888912605208) (lf 6510092317) (lf 6510092317)) (node (lf 48933703852103) (lf 7896125303430559924288) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 9002803819577788989454) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 13087408156) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060943) (lf 11677319196) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 891797947900542990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936173) (lf 1153051257046138902) (lf 17248936173) (lf 17248936173))) (node (node (lf 114910844559497) (lf 13691543628) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702859460757) (lf 639006) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 1062950677531951160) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 8560226107782356140102) (lf 1024123) (lf 1024123))) (node (node (lf 963870386017198226) (lf 9664315422) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362575901) (lf 138550545711156) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 7674674271766769500168) (lf 8389369933) (lf 8389369933)) (lf 3293461))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 774702704026288152) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013063) (lf 9298122900026426048596) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 9003056021156922195982) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 10939990040) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 819750793317302300) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556881) (lf 1044920335634071572) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248886961) (lf 1153035864822644772) (lf 17248886961) (lf 17248886961))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 918833285130780702) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1098992666072973339) (lf 6510288983) (lf 6510288983)) (node (lf 140753999085758) (lf 1153056757825585222) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 3825410069) (lf 16912613500) (lf 3825410069) (lf 3825410069)) (node (lf 4362592287) (lf 13690847308) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 1153035862943596552) (lf 1843423) (lf 1843423)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 8264961083723387158552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 891797947497889800) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 9002839851673342902292) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 105564055535644) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783057) (lf 918839882200645660) (lf 106114751783057) (lf 106114751783057)) (node (lf 5973385237) (lf 936838887815544859) (lf 5973385237) (lf 5973385237)) (node (lf 7852433461) (lf 9076843010646034153510) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 1008922877850550356) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 954873077803057182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 1108015258624950299) (lf 119311441666201) (lf 119311441666201)) (node (lf 3219847) (lf 1153049062452035672) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007061) (lf 105562780581952) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197695665) (lf 7896071249239915102252) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564909264) (lf 7674584201973245181964) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 8265096191712208519192) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472298815690) (lf 828747552983023628) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16980484301) (lf 1153012774138593302) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 109962102112286) (lf 96216999387275) (lf 96216999387275)) (node (lf 29140480991253) (lf 117653516173340) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1071947981182058534) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 1153055656837546032) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 95667175669788) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532897432) (lf 95669054717996) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810587) (lf 9002677715489687502856) (lf 1810587) (lf 1810587)) (lf 3391755)) (node (node (lf 6241361933) (lf 900803493189877784) (lf 6241361933) (lf 6241361933)) (node (lf 47834058006599) (lf 8265006135112823734324) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 1153035863212032012) (lf 1990891) (lf 1990891)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 1297089473536032792) (lf 95667712540696) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 48933166964745) (lf 1135012667535769664) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 8781478919489890746382) (lf 16443547813) (lf 16443547813))) (node (node (lf 684626317392527492) (lf 107213927612460) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 91277957943850287122169870) (lf 13422362652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 1062934733740933134) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040927441) (lf 7969786163542802956324) (lf 16040927441) (lf 16040927441))) (node (node (lf 936845489248256140) (lf 14228414548) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424759956) (lf 16912449566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 936857582399258694) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 1153035867104346182) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1253401) (lf 138548129792030) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 123157516910646) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1153022668803866632) (lf 15101305037) (lf 15101305037)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 9297933715856727310360) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125705) (lf 90170356359204) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 6789077440436839301140) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 900809545872900120) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959783715651726) (lf 900818886352863260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399313) (lf 738675561106538518) (lf 14027399313) (lf 14027399313)) (node (lf 1071986469257216176) (lf 1153055656032239652) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 46730922074131) (lf 900827140743299136) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107859607) (lf 1135006070465789982) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 140751448268880) (lf 6510288981) (lf 6510288981)) (node (lf 2105597) (lf 8707908152260916215888) (lf 2105597) (lf 2105597))) (node (node (lf 3825410057) (lf 94567664304172) (lf 3825410057) (lf 3825410057)) (node (lf 12953575607) (lf 138552693194836) (lf 12953575607) (lf 12953575607)) (node (lf 6510338129) (lf 8707908112678497615880) (lf 6510338129) (lf 6510338129)) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 9298023787849274884120) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 1044920334828765192) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1153030366190682132) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401546) (lf 112163272884252) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460909) (lf 1135012667535654940) (lf 12953460909) (lf 12953460909)) (node (lf 134704738771155) (lf 1044925283906158628) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 7969885249331675054128) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136316053) (lf 10201727000) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 954875276826345502) (lf 3825655833) (lf 3825655833)) (node (lf 123709622395033) (lf 1099009161364930670) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326211) (lf 1153051262549065832) (lf 3326211) (lf 3326211))) (node (node (lf 972878684850667668) (lf 963880281084444744) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1153027620231119024) (lf 7822338316140471222316) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876647) (lf 8707610877302113878028) (lf 876647) (lf 876647)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 245788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464460) (lf 1044920335097200652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 7969885235038023893014) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 123158389325854) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 1008922871206674460) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232641372183) (lf 828759098861748272) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913337) (lf 8560181064089500958776) (lf 7986913337) (lf 7986913337))) (node (node (lf 47830836371463) (lf 112159850332188) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 11543363628) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 7674521149379438624776) (lf 1728715) (lf 1728715)) (lf 3260685)) (node (node (lf 6375596047) (lf 963853888912588824) (lf 6375596047) (lf 6375596047)) (node (lf 12027736550504854511622) (lf 7822338320538517733428) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8929278100447367282850) (lf 1153049057351761932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 4362330141) (lf 810731499300306968) (lf 4362330141) (lf 4362330141)) (node (lf 8486466154191170060422) (lf 7822284278442500816950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 9002686725987477143566) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188989884648439812) (lf 3416479) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488437388) (lf 109955994861596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028331806735) (lf 140747891376140) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958123) (lf 9002947939163911618582) (lf 1958123) (lf 1958123))) (node (node (lf 97316511015053) (lf 12080021539) (lf 97316511015053) (lf 97316511015053)) (node (lf 103916265447589) (lf 11543085086) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 1062946279485440048) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852597305) (lf 8707800052675719594040) (lf 7852597305) (lf 7852597305))) (node (node (lf 84023517546408279848181766) (lf 1179678) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564827) (lf 11677581358) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (lf 3244303))) (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 112160387203096) (lf 1400995) (lf 1400995)) (node (lf 7047159881) (lf 918844280381472840) (lf 7047159881) (lf 7047159881)) (node (lf 7047274535) (lf 1153030365788028942) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803498022609028) (lf 13087408206) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403519221927) (lf 15033171996) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513254010252525640) (lf 738675560972320788) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248919785) (lf 1153030367264423972) (lf 17248919785) (lf 17248919785))) (node (node (lf 3422724115) (lf 16913031292) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 1135001672419213342) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 1098987171132375110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719037) (lf 8707908146763358076998) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910025) (lf 12886081600) (lf 1677910025) (lf 1677910025)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 8781541966586139164680) (lf 6510338135) (lf 6510338135)) (lf 3244321))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 810731501045317656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906121) (lf 698139315229851656) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 7969741118750436147220) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270128132100) (lf 1008895936929988632) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369129474381430828) (lf 1135006070465789980) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309199059) (lf 1044920335768289302) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 1153030367398641702) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 1135014321366990912) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 1008906378532012062) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 1062977065811017832) (lf 5973286937) (lf 5973286937)) (node (lf 17249050849) (lf 1153051260938453072) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462613) (lf 1135002773273673774) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564847) (lf 8264925065921484406828) (lf 1564847) (lf 1564847)) (node (lf 123709890961617) (lf 1153052355618258952) (lf 123709890961617) (lf 123709890961617)) (lf 3506477))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 9298059816646293913624) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241787981) (lf 140747891343368) (lf 6241787981) (lf 6241787981)) (node (lf 68726792233005) (lf 9002983966861419020308) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789794827) (lf 123158389325852) (lf 43432789794827) (lf 43432789794827)) (node (lf 3557187603) (lf 1135017065582231580) (lf 3557187603) (lf 3557187603)) (node (lf 990910679573217428) (lf 140748495478820) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1103514964915290292) (lf 1153035865627951152) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230218758660702340) (lf 918817896531591192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719541) (lf 117653516173342) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627771322520) (lf 1152998479547695112) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3547567)) (node (node (lf 253979) (lf 117657408553038) (lf 253979) (lf 253979)) (node (lf 5704884297) (lf 7084369475098456277038) (lf 5704884297) (lf 5704884297)) (node (lf 1990885) (lf 7969822179145682452492) (lf 1990885) (lf 1990885)) (lf 3277113)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 6510092319) (lf 918817891967811608) (lf 6510092319) (lf 6510092319)) (node (lf 5973286983) (lf 8265105215404137693238) (lf 5973286983) (lf 5973286983)) (node (lf 7852564517) (lf 7969741115451901263886) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189316623) (lf 123151745007644) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 747682759824424974) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958063) (lf 1153040261929697302) (lf 1958063) (lf 1958063))) (node (node (lf 114910844559503) (lf 13087801408) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702591025317) (lf 12885426206) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 140749300785200) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825528) (lf 8560262128882793775160) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782161559) (lf 105562780467230) (lf 118209782161559) (lf 118209782161559)) (node (lf 855787295240175770) (lf 109963242962996) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820749) (lf 7674638242969750470664) (lf 6241820749) (lf 6241820749)) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 123155503644696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852041) (lf 7896161338824648720460) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 8560262105793049591822) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033287691) (lf 107212584484888) (lf 5033287691) (lf 5033287691)) (node (lf 131403384971431) (lf 918828887084204060) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432137) (lf 891797948303196180) (lf 14027432137) (lf 14027432137)) (node (lf 17248919729) (lf 8781587017975575740452) (lf 17248919729) (lf 17248919729))) (node (node (lf 82814444134824463330082835) (lf 918841537910636588) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638307581975) (lf 819754091852234782) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1044949473161969744) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249001711) (lf 1153051260267364422) (lf 17249001711) (lf 17249001711))) (node (node (lf 48929945346057) (lf 14228258900) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091053) (lf 116561655005256) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 8560226073697495678984) (lf 6376054815) (lf 6376054815)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 9297969744653746339864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874296258696) (lf 792718755695558664) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638241481) (lf 7969822183543728963604) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787531) (lf 107213926793244) (lf 112709673787531) (lf 112709673787531)) (node (lf 167130062790700) (lf 1008906378532012060) (lf 167130062790700) (lf 167130062790700)) (node (lf 5704933397) (lf 792723704772952100) (lf 5704933397) (lf 5704933397)) (node (lf 1108019665060905138) (lf 8560262118987189125158) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 83418980732527781374738436) (lf 112163272900684) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 105558351282206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764505) (lf 140753058881640) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 8707908156658962727000) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 900819990696493110) (lf 119309428007063) (lf 119309428007063)) (node (lf 141300197744825) (lf 8264961094718503436332) (lf 141300197744825) (lf 141300197744825)) (node (lf 1013431976714764496) (lf 1152999579327774732) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 9298077831044803428376) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 738675560435449868) (lf 7315496973) (lf 7315496973)) (node (lf 15906726061) (lf 9076861015148939018260) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961593097067773902854) (lf 107213926793246) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12282388627) (lf 1008918473160097820) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 972868789379727398) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1153040263674527792) (lf 16577880279) (lf 16577880279))) (node (node (lf 17044108140563) (lf 9663922204) (lf 17044108140563) (lf 17044108140563)) (node (lf 105565532897460) (lf 1008923970718318622) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 6789068426640514777096) (lf 1827037) (lf 1827037)) (lf 3260681)) (node (node (lf 4093878293) (lf 10200776728) (lf 4093878293) (lf 4093878293)) (node (lf 1459221260487163908) (lf 900815588220796974) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1990887) (lf 8707754992490189996044) (lf 1990887) (lf 1990887)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 6510092313) (lf 1008889885857398808) (lf 6510092313) (lf 6510092313)) (node (lf 57729796874311) (lf 8265060184905422045248) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 1153018271159943182) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 13087408158) (lf 110510650499205) (lf 110510650499205)) (node (lf 25841409253391) (lf 12080021532) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 936833944174329870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960209) (lf 1153052356557783062) (lf 16040960209) (lf 16040960209))) (node (node (lf 792713258540826760) (lf 13691805772) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322458773) (lf 14227767326) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 1071957876786708536) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007731) (lf 8707800060372300988486) (lf 1007731) (lf 1007731))) (node (node (lf 7896026202252887867526) (lf 116557896908830) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389140541) (lf 105565330604086) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 7969822176946659196936) (lf 6241755165) (lf 6241755165)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3211609) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 7822194189957278826520) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107132035271) (lf 9298167936022699835476) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9003074035555431710734) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 900815587817930780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 1062934734143586324) (lf 14027432081) (lf 14027432081)) (node (lf 15638077617) (lf 8560262117887677497380) (lf 15638077617) (lf 15638077617))) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 954862082686615582) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 1098992668690514000) (lf 5973401673) (lf 5973401673)) (node (lf 140753998954686) (lf 8560262142076933308496) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 5972893717) (lf 783720902826508332) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 123158993305676) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 8560262102494514708488) (lf 1827031) (lf 1827031)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 7379562404179991855128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 891787501265010696) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133265261412394) (lf 7969885233938512265236) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 774698310208405636) (lf 107215269134364) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460911) (lf 105558351282204) (lf 12953460911) (lf 12953460911)) (node (lf 6241820693) (lf 936838892849070116) (lf 6241820693) (lf 6241820693)) (node (lf 68727329169461) (lf 9076861025044543668262) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235091) (lf 1008923977362178134) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 963880277192015902) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 1108015261108060268) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227907) (lf 9076861052532334362712) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007049) (lf 954868683783176256) (lf 119309428007049) (lf 119309428007049)) (node (lf 869299194305118384) (lf 8265006130714777223212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214430691536) (lf 7969732107153134878732) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 9298113859841822457880) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769868) (lf 891797947766325260) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16980484269) (lf 7674674279463350894614) (lf 16980484269) (lf 16980484269))) (node (node (lf 96216999387271) (lf 109964249595934) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 123151745400860) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1098969578946330662) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 1153056756349190192) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650327059) (lf 98965710602268) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532881048) (lf 105564659515436) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827027) (lf 6124994647185017716744) (lf 1827027) (lf 1827027)) (lf 3178765)) (node (node (lf 85837127663780156267462668) (lf 918817891967795224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027664488512367419398) (lf 9298023803242437673012) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1925315) (lf 8560262104693537964044) (lf 1925315) (lf 1925315)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 98966247473176) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 9298113881832055013440) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 7969885230639977381902) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 95668451541038) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524510375) (lf 13690830876) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412361) (lf 1071941932995690510) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040927409) (lf 7674674287159932289060) (lf 16040927409) (lf 16040927409))) (node (node (lf 936845489248256136) (lf 14362632278) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002839869819446395028) (lf 864785690750451742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 972886381565771846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050138345532) (lf 8560262136579375169606) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677910037) (lf 11543904300) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 109964048269376) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 7674737322161552801800) (lf 16980386013) (lf 16980386013)) (lf 3522845))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 7527055291976643887128) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 129752774959212) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 8707538824106122330132) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674763) (lf 900827138058944536) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781505959783715618958) (lf 918833285130780700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206673) (lf 747682760361295894) (lf 15101206673) (lf 15101206673)) (node (lf 1153052362329948336) (lf 7969786164642314584102) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 46731190509587) (lf 918841539252813888) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 900819985864507422) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 1044953871208480856) (lf 5973385289) (lf 5973385289)) (node (lf 17249050849) (lf 9003056057440805912656) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972893705) (lf 900815592649981998) (lf 5972893705) (lf 5972893705)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (node (lf 6510288977) (lf 1153049057083326472) (lf 6510288977) (lf 6510288977)) (lf 3309863))) (node (node (node (lf 1543626759) (lf 3359083) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 7527172385566955733016) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1062934733338279944) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 8707800032884510294036) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 13086867484) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 918844280247222300) (lf 11879686289) (lf 11879686289)) (node (lf 134705007239381) (lf 1062939682415673380) (lf 134705007239381) (lf 134705007239381)) (node (lf 134705544077493) (lf 8560181059691454447664) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 783709907710230552) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 963882476215304222) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905638600) (lf 1108016360619688046) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3350935) (lf 9076870070726705397868) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850667656) (lf 1135017066924834888) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620096901296) (lf 1008900880974069804) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 843811) (lf 1153012773467504652) (lf 843811) (lf 843811)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 94560953024540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472298815628) (lf 1062934733606715404) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1648378493627318318) (lf 8560181045397803286550) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95667176464522) (lf 11544059948) (lf 95667176464522) (lf 95667176464522)) (node (lf 93091568025198314593337364) (lf 1135023662652096540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 891809493645049904) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815065) (lf 8707755016679445807160) (lf 7986815065) (lf 7986815065))) (node (node (lf 47832447049751) (lf 9664315420) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 123156845821996) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 8707538817509052563464) (lf 1728667) (lf 1728667)) (lf 3293453)) (node (node (lf 34636696838159) (lf 1008889885857382424) (lf 34636696838159) (lf 34636696838159)) (node (lf 118210990497927) (lf 8265096207105371308084) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 9003074034455920082956) (lf 1876069) (lf 1876069)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 6509813789) (lf 819738698689265688) (lf 6509813789) (lf 6509813789)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893029) (lf 1153003977508569102) (lf 893029) (lf 893029))) (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 112155286552604) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 698139315632504846) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1153035863883120662) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059469) (lf 12080930868) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447573) (lf 11677319198) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 1071953478740197424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852466233) (lf 8781587028970692018232) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615582834835) (lf 94567664025630) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 116559910174766) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 7674593206973476683784) (lf 6510321741) (lf 6510321741)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 10201186328) (lf 1466531) (lf 1466531)) (node (lf 5973286921) (lf 7822338331533634011208) (lf 5973286921) (lf 5973286921)) (node (lf 7986864231) (lf 8707800029585975410702) (lf 7986864231) (lf 7986864231))) (node (node (lf 1138699) (lf 116561319952468) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 16912449564) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513262256791076936) (lf 747682760227078164) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 15906709713) (lf 7969930278730879074340) (lf 15906709713) (lf 15906709713))) (node (node (lf 5570207763) (lf 783720904101576748) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508519) (lf 810743593928343582) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 1107994370387132486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204256988) (lf 9003056051943247773766) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3825410071) (lf 13422952520) (lf 3825410071) (lf 3825410071)) (node (lf 16980123837) (lf 123158187999296) (lf 16980123837) (lf 16980123837)) (node (lf 6510338127) (lf 9002902895471056437256) (lf 6510338127) (lf 6510338127)) (lf 3277089))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 7822230218754297856024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874766045382) (lf 698140414741495816) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 8560036929110215540756) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121271134789642) (lf 13086474268) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 167129056133164) (lf 900819985864507420) (lf 167129056133164) (lf 167129056133164)) (node (lf 14295916691) (lf 1062934734277804054) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395719213236274) (lf 8707800042780114944038) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46732801187861) (lf 918844280247222307) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 1135007169977434142) (lf 135801968320663) (lf 135801968320663)) (node (lf 103971162662587912732344344) (lf 1071984265065775208) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249050817) (lf 1153052360450097232) (lf 17249050817) (lf 17249050817))) (node (node (lf 119307280507029) (lf 918833289694380084) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 1153056753664835592) (lf 141302345474257) (lf 141302345474257)) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 918817892102406168) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315529805) (lf 698136016963354636) (lf 7315529805) (lf 7315529805)) (node (lf 13429788191944845590572) (lf 9076770943156391444500) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43433863536651) (lf 138551552344092) (lf 43433863536651) (lf 43433863536651)) (node (lf 12282405043) (lf 112155421147164) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109332) (lf 792724804284579878) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135041811574325428) (lf 8560262124484747264048) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954862087049461892) (lf 83572548026392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107974297) (lf 123151745400862) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 8707502788712033533960) (lf 778323) (lf 778323)) (lf 3178761)) (node (node (lf 1269907) (lf 123154966773838) (lf 1269907) (lf 1269907)) (node (lf 5704851461) (lf 819750794927980590) (lf 5704851461) (lf 5704851461)) (node (lf 1876163) (lf 8707691942095406694412) (lf 1876163) (lf 1876163)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 4362313753) (lf 83568118448152) (lf 4362313753) (lf 4362313753)) (node (lf 7047028807) (lf 9298059838636526469184) (lf 7047028807) (lf 7047028807)) (node (lf 827429) (lf 1153012773601722382) (lf 827429) (lf 827429))) (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026184060967) (lf 138546786844700) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 792718756098211854) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911023) (lf 1153049058022850582) (lf 16040911023) (lf 16040911023))) (node (node (lf 97316510998665) (lf 13423108168) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025301) (lf 13422362654) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 891813891691561016) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 9076861034940148318264) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 819738705199775878) (lf 109960827043870) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548349) (lf 116560312827956) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1153018270757289992) (lf 8389369941) (lf 8389369941)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 7379472332187444281368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 9298122895628379537484) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 8781623034677966864398) (lf 7986798631) (lf 7986798631))) (node (node (lf 80396297311661228071944203) (lf 89620398456856) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015105872015) (lf 1008900880973791260) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724066449) (lf 936833944576983060) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906513073) (lf 9002947946860493013028) (lf 15906513073) (lf 15906513073))) (node (node (lf 10134659219) (lf 107213927071788) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 864790088797028382) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 1062963871671484496) (lf 5973401685) (lf 5973401685)) (node (lf 17249001695) (lf 1153052359779008582) (lf 17249001695) (lf 17249001695))) (node (node (lf 48932092846103) (lf 14362476630) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592311) (lf 117661166649416) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 8707800026287440527368) (lf 6375989279) (lf 6375989279)) (lf 3260709))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652258) (lf 7379517368183718068248) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8560262142083443769480) (lf 828747552714588168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542600) (lf 8560117993903508357140) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743109) (lf 95668450738204) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 1135007169977434140) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241853525) (lf 828752501791981604) (lf 6241853525) (lf 6241853525)) (node (lf 8389566549) (lf 8781623047872106397734) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 117653516173347) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 1008911876090232862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 1071986464089030764) (lf 123709622509769) (lf 123709622509769)) (node (lf 3187075) (lf 9003056061838852423768) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 918834389206007862) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557171377) (lf 7527136367765052981292) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942040) (lf 9002677717688710758412) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651596) (lf 954846689524039704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 747682759690207244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 7674584207470803320854) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863866925062) (lf 105564055535646) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8929043885775664726162) (lf 1135019264605519900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587159) (lf 1044926383417786406) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 9076861030542101807152) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650343447) (lf 1179676) (lf 30238650343447) (lf 30238650343447)) (node (lf 864792845495992472) (lf 1135024762163740702) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 7969660047360073564168) (lf 1810643) (lf 1810643)) (lf 3293449)) (node (node (lf 6241361941) (lf 774702701744455704) (lf 6241361941) (lf 6241361941)) (node (lf 1459221260487196676) (lf 8264961099116549947444) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1892547) (lf 1153030365653811212) (lf 1892547) (lf 1892547)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 1297089471254331416) (lf 1134990677302820888) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 44535120453641) (lf 9298077853035035983936) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 7305739393590442262542) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 1335440) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770711055) (lf 12214255644) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 972862741193359374) (lf 1712209) (lf 1712209)) (node (lf 16040960177) (lf 7674593222366639472676) (lf 16040960177) (lf 16040960177))) (node (node (lf 936828446616682632) (lf 1335374) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 14362001438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 140749837656120) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007723) (lf 9002947965552190685254) (lf 1007723) (lf 1007723))) (node (node (lf 963870386017198214) (lf 117657408552990) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074925) (lf 109963377180726) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 8707691939896383438856) (lf 8389369885) (lf 8389369885)) (lf 3211543))) (node (node (node (lf 73733) (lf 3359067) (lf 73733) (lf 73733)) (node (lf 1026919682631049378) (lf 7895981166252251250712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455614601) (lf 9298167937122211463254) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 9076861011850404134926) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 864780748853870616) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 963865983540641820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206729) (lf 1071941933398343700) (lf 15101206729) (lf 15101206729)) (node (lf 17248690353) (lf 8707836070477622345764) (lf 17248690353) (lf 17248690353))) (node (node (lf 1220629) (lf 918841538044854318) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 963869282075574302) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 1098992666543030352) (lf 5973401625) (lf 5973401625)) (node (lf 140753462083774) (lf 8707836094666878156880) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 31337759285257) (lf 900814493138354220) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 15033172046) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 8707836055084459556872) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3260777) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 864774696573861912) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 936833943771676680) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 8560181044298291658772) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 109962102112284) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702673) (lf 954868679756480540) (lf 11879702673) (lf 11879702673)) (node (lf 7852433429) (lf 936838890701586468) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 1153052357631524902) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190661) (lf 83572547616792) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655861) (lf 1008916274136809502) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493337) (lf 1108015258960576620) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260675) (lf 1153055659521900632) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 1135012668878323776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 7527172396562072010796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1153011673955860492) (lf 843877) (lf 843877)) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 8265105198911463276568) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 936833944040112140) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906480301) (lf 1153022669743390742) (lf 15906480301) (lf 15906480301))) (node (node (lf 783705509597364358) (lf 112163272884254) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864357) (lf 138546787237916) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1107976778201088038) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 7674737348549831868472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836371475) (lf 105562780467228) (lf 47830836371475) (lf 47830836371475)) (node (lf 94905178124558540946620442) (lf 109962706092076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 6789077433839769534472) (lf 1827019) (lf 1827019)) (lf 3195149)) (node (node (lf 2080563215) (lf 83568118431768) (lf 2080563215) (lf 2080563215)) (node (lf 12027736546106405347334) (lf 7527172400960118521908) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1990851) (lf 8707836057283482812428) (lf 1990851) (lf 1990851)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 100065759117336) (lf 319523) (lf 319523)) (node (lf 5973352521) (lf 8265105220901695832128) (lf 5973352521) (lf 5973352521)) (node (lf 7449944167) (lf 8560181040999756775438) (lf 7449944167) (lf 7449944167))) (node (node (lf 900799099506311300) (lf 107215269789760) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318524510351) (lf 639004) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750395977) (lf 1107970730014720014) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936145) (lf 7674737337554715590692) (lf 17248936145) (lf 17248936145))) (node (node (lf 936845489248239752) (lf 15033720928) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857884217955877012) (lf 918828887084204062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1044943975603830854) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852565098911132447113276) (lf 8707836089169320017990) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13745439023113) (lf 11678122030) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 112163071557696) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 7969885227341442498568) (lf 14832804045) (lf 14832804045)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 7822203197156533583896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107668971721) (lf 130852286586990) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 9002686729286012026900) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 918841536568459288) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 954862082686615580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229187940496) (lf 792718756635082774) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153052362061512880) (lf 1153018272770555942) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 46732801122323) (lf 107215269249088) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669463) (lf 918834384642424862) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 1062968269717995608) (lf 5973385241) (lf 5973385241)) (node (lf 2105569) (lf 9076843033735778336848) (lf 2105569) (lf 2105569))) (node (node (lf 5973155865) (lf 918829991159496750) (lf 5973155865) (lf 5973155865)) (node (lf 1581247) (lf 138553498501216) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 8781713103371979554824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 7822320290746845429784) (lf 15772016811) (lf 15772016811)) (node (lf 5436448843) (lf 1071941932593037320) (lf 5436448843) (lf 5436448843)) (node (lf 1071986469458493610) (lf 9002947938064399990804) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918828891648401540) (lf 116561319460892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953460881) (lf 954873077803057180) (lf 12953460881) (lf 12953460881)) (node (lf 134704738771093) (lf 1071946881670430756) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 8707755012281399296048) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 810731505810817156) (lf 810731505474502680) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 1008918473160097822) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905638552) (lf 140753461534830) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3449251) (lf 9076897092324469669996) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850651272) (lf 112159850348620) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 13060808272824844976162) (lf 7969786150348663422988) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3506487))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 98959536406556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139655) (lf 1071941932861472780) (lf 44535523139655) (lf 44535523139655)) (node (lf 13503516619794991923246) (lf 8707754997987748134934) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95667176464518) (lf 13087637548) (lf 95667176464518) (lf 95667176464518)) (node (lf 101716973740197) (lf 1008923970718318620) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 936845489918836784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815033) (lf 8781541992974418231352) (lf 7986815033) (lf 7986815033))) (node (node (lf 84022336846697872777953286) (lf 116557896908828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548443) (lf 105564793733166) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1153003977105915912) (lf 1663131) (lf 1663131)) (lf 3326221)) (node (node (lf 52228882882575) (lf 1134990677302804504) (lf 52228882882575) (lf 52228882882575)) (node (lf 1035945575462789314) (lf 9298167918430513791028) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 9076861010750892507148) (lf 7315726437) (lf 7315726437)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 4362330137) (lf 864774695634059288) (lf 4362330137) (lf 4362330137)) (node (lf 1646665) (lf 9298023804341949300790) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 6125057700878335901710) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188989885655097350) (lf 3473789) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 26941189349415) (lf 5234737180) (lf 26941189349415) (lf 26941189349415)) (node (lf 43435743043599) (lf 698140415144149006) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958119) (lf 8560262110191096102934) (lf 1958119) (lf 1958119))) (node (node (lf 97316511015049) (lf 12215148598) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702859493557) (lf 12080021534) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 1098975076504469552) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047159865) (lf 9002947957855609290808) (lf 7047159865) (lf 7047159865))) (node (node (lf 100615582834823) (lf 95667175669790) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 123156980039726) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1153012773199069192) (lf 8389402717) (lf 8389402717)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 8265096218100487585864) (lf 7047028745) (lf 7047028745)) (node (lf 7449927751) (lf 9002947934765865107470) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 138551552508028) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 864785690750451740) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791060552) (lf 792718756500865044) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906709681) (lf 8560226089090658467876) (lf 15906709681) (lf 15906709681))) (node (node (lf 3422740499) (lf 878297596391964716) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508503) (lf 819750793317302302) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 140750777180230) (lf 1777753) (lf 1777753)) (node (lf 1153060609204125884) (lf 1153049061244076102) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 5972893719) (lf 13691387980) (lf 5972893719) (lf 5972893719)) (node (lf 12685058221) (lf 112163608428616) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1153030365385375752) (lf 6510338079) (lf 6510338079)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 7896017195049270280216) (lf 100617059360903) (lf 100617059360903)) (node (lf 972891882211819656) (lf 738675560167014408) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1621353597059760200) (lf 7305739396888977145876) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9887797121271134789636) (lf 1335324) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1369129474381430828) (lf 100060793061404) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 1071941933532561430) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 9002947947960004640806) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801122309) (lf 918844288233209928) (lf 46732801122309) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 900825483422728222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 1099005862830047336) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224555201) (lf 1153055658985029712) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 101715094462601) (lf 954862086713409588) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543153) (lf 7822230229749414133804) (lf 4362543153) (lf 4362543153)) (node (lf 141302345441489) (lf 7305550241306580729868) (lf 141302345441489) (lf 141302345441489)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 7822338305145354944536) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448781) (lf 698139315498287116) (lf 5436448781) (lf 5436448781)) (node (lf 13429720636300764741676) (lf 9003056024455457079316) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43433863667727) (lf 1335326) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 954875276826345500) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 891803996086911014) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 8707836077074692112432) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813060) (lf 954846693550620696) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115288719513) (lf 963886874261880862) (lf 106115288719513) (lf 106115288719513)) (node (lf 679963) (lf 1152999579059339272) (lf 679963) (lf 679963)) (lf 3211529)) (node (node (lf 1269899) (lf 1135023663994601556) (lf 1269899) (lf 1269899)) (node (lf 1459212463857270788) (lf 8265006131814288850990) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1876131) (lf 7969885229540465754124) (lf 1876131) (lf 1876131)) (lf 3473723)))) (node (node (node (node (lf 9518673074317735018500) (lf 3359055) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 6509797401) (lf 954846689523646488) (lf 6509797401) (lf 6509797401)) (node (lf 4899528713) (lf 7822338327135587500096) (lf 4899528713) (lf 4899528713)) (node (lf 15906709733) (lf 7969786151448175050766) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 13086515228) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637904994319) (lf 11543085084) (lf 34637904994319) (lf 34637904994319)) (node (lf 100948774286038799349235726) (lf 828747553117241358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960233) (lf 9076861016248450646038) (lf 16040960233) (lf 16040960233))) (node (node (lf 114908697043081) (lf 13423370312) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996881045) (lf 13690830878) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1044936279022436408) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693417238545760312) (lf 7969930297422576746566) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 963853893275631750) (lf 112159850332190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575917) (lf 123157382692916) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 7305739390291907379208) (lf 6241820701) (lf 6241820701)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3539287) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 7527046284777389129752) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 8265105231896812109908) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 9002983963562884136974) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 107212584501272) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 810743593928343580) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206733) (lf 972862741596012564) (lf 15101206733) (lf 15101206733)) (node (lf 17248886993) (lf 9076734923155465437220) (lf 17248886993) (lf 17248886993))) (node (node (lf 14161191059) (lf 1008913530458210348) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 900818886352863262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 1071971070926241872) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753999085790) (lf 1153055658313941062) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1677893641) (lf 15033565280) (lf 1677893641) (lf 1677893641)) (node (lf 4362592303) (lf 123158724870216) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 9002947931467330224136) (lf 15101321431) (lf 15101321431)) (lf 3309861))) (node (node (node (lf 738671712145571973) (lf 3178857) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1035923583015338118) (lf 7527091320773662916632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874766045320) (lf 891787497707888648) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1925227) (lf 8707691946493453205524) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 100059182293020) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 900825483422728220) (lf 11879702701) (lf 11879702701)) (node (lf 7852466261) (lf 891802896575283236) (lf 7852466261) (lf 7852466261)) (node (lf 8389566517) (lf 9076770953051996094502) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840616371656237060) (lf 963886881576763476) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651826838) (lf 1135012667535654942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 1099008061853302892) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 9076843038133824847960) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 918839886764146752) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197728441) (lf 864785691690139692) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 1153003977374351372) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326257))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 7896161310237346398232) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 792718755963994124) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 7305658333195195957270) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593105864873598982) (lf 107215269134366) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482805) (lf 116553870327836) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1062940781927301158) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 1153052358302613552) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830836387863) (lf 94567664025628) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717040857240) (lf 1135030259721961502) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 8707529810309797806088) (lf 1810635) (lf 1810635)) (lf 3326217)) (node (node (lf 4093878285) (lf 864774695634042904) (lf 4093878285) (lf 4093878285)) (node (lf 1630279) (lf 7822284277342989189172) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8707800028486463782924) (lf 1892515) (lf 1892515)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 1297089473536049176) (lf 94568200896536) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 57730333745223) (lf 1008911876090347584) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 7674674275065304383502) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187435657) (lf 1597584) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 12885426204) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 1044920335231418382) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248936169) (lf 7674638258362913259556) (lf 17248936169) (lf 17248936169))) (node (node (lf 7674638247921714299016) (lf 1597518) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002857885867424759972) (lf 15033171998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 936857584546742342) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 9076734941847163109446) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 123154966773790) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 117659958689846) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 9002839845076273135624) (lf 15101305045) (lf 15101305045)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 8264916047727113371672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 85221547401228) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 1153052356020912142) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888523) (lf 878307490654584856) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781442908838841073806) (lf 819754091852234780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085524113) (lf 140747891441684) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153052362330144944) (lf 9076861023945032040484) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 29138736029715) (lf 107214061289518) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015777091735) (lf 1008905279020367902) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1107999867945271376) (lf 53332287332425) (lf 53332287332425)) (node (lf 135255903944894) (lf 1153040265822011472) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 48929945329673) (lf 918828891647868972) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228243487) (lf 123159530176596) (lf 4228243487) (lf 4228243487)) (node (lf 6510338137) (lf 1153040260990173192) (lf 6510338137) (lf 6510338137)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 8265006119719660945432) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 972862740790706184) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 9002902902068126203924) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046280383705464964) (lf 109964249595932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1008911876090232860) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 972867689868099620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 7674737344151785357360) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235077) (lf 83572547633176) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543159) (lf 1135017065582231582) (lf 4362543159) (lf 4362543159)) (node (lf 119311307448473) (lf 140753327317100) (lf 119311307448473) (lf 119311307448473)) (node (lf 3318163) (lf 9076861061328427384936) (lf 3318163) (lf 3318163))) (node (node (lf 972861642219094152) (lf 109960827093064) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151792) (lf 7822320301741961707564) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876645) (lf 7305658327697637818380) (lf 876645) (lf 876645)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 9298122867041077215256) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 972862741059141644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 7674737329858134196246) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79174434898054) (lf 13086867486) (lf 79174434898054) (lf 79174434898054)) (node (lf 64325255864341) (lf 963886874261880860) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 140748629696550) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913385) (lf 7969885253729721565240) (lf 7986913385) (lf 7986913385))) (node (node (lf 47832446984211) (lf 109960827043868) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564861) (lf 112161729380396) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 7305586267904576503816) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 4228112399) (lf 954846689523630104) (lf 4228112399) (lf 4228112399)) (node (lf 12027736550504451858438) (lf 7822320306140008218676) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1990819) (lf 9076770938758344933388) (lf 1990819) (lf 1990819)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 7047094345) (lf 9298122889031309770816) (lf 7047094345) (lf 7047094345)) (node (lf 7986815079) (lf 8707754993589701623822) (lf 7986815079) (lf 7986815079))) (node (node (lf 900803497552822404) (lf 112161125957708) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015240155303) (lf 14227767324) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632502292552) (lf 140747891392526) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17248936113) (lf 7969885242734605287460) (lf 17248936113) (lf 17248936113))) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 954857684640038942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1062958374113345606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719085) (lf 9002983994349209714758) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759301653) (lf 12080775220) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107741) (lf 12885540928) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 8560181037701221892104) (lf 16980353237) (lf 16980353237)) (lf 3440927))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 10847144912193109418018) (lf 7379508360984463310872) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119311039013001) (lf 698134917183275016) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781959) (lf 1153003977911222292) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997285959254020) (lf 954852741401444376) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 963869282075574300) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 891797948437413910) (lf 5839167571) (lf 5839167571)) (node (lf 1153051262549885104) (lf 7969885243834116915238) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 29139004497941) (lf 954870336271843392) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 954863182198259742) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 1071975468972752984) (lf 6510288969) (lf 6510288969)) (node (lf 2105537) (lf 1153049061915164752) (lf 2105537) (lf 2105537))) (node (node (lf 48932092846089) (lf 95667175931950) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819292335) (lf 7527055302971760164908) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 9076861008551869251592) (lf 123710025179345) (lf 123710025179345)) (lf 3375405))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 7896107267041817853976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 1098963530357309448) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1153035863748902932) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 117660831105052) (lf 1171471) (lf 1171471)) (node (lf 864788446912544912) (lf 963880277192015900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134705007206549) (lf 1098968479434702884) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980596) (lf 9002902917461288992816) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954846693886673028) (lf 864774701003046936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 1135019264605519902) (lf 4362543129) (lf 4362543129)) (node (lf 977398781112287384) (lf 140753864188020) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3482023) (lf 1153055660864077932) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 954875280852942924) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9298122878036193493036) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1153018271025725452) (lf 1892581) (lf 1892581)) (lf 3522871))) (node (node (node (lf 1188963496369373188) (lf 3375485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8707709976289488486540) (lf 100059182252060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028331806791) (lf 1098963530625744908) (lf 61028331806791) (lf 61028331806791)) (node (lf 1648378493627121710) (lf 1153030366324899862) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 95667109314694) (lf 11678277678) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740181) (lf 1135024762163740700) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 972874286937866288) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986683961) (lf 1153030368606601272) (lf 7986683961) (lf 7986683961))) (node (node (lf 84023517438318590189256710) (lf 123154966773788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564851) (lf 109962840309806) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 7305649318299359805448) (lf 999920077649821850) (lf 999920077649821850)) (lf 3162383)) (node (node (lf 86441664369572064459407374) (lf 10200793112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 963880284776317062) (lf 7379562420672666271798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852597349) (lf 1153051256375050252) (lf 7852597349) (lf 7852597349)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p30431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87402c81bb010e1db442087bb0482438e14690e19d56437e34b8eb0a1bb0a2c12050db80b206fc37f8705010e3ac47578ead0ede1db431986c70fd6210440487bb21aa3a5486b83451cda13cc1fb862721b31cac75550d78dea1cac2758eab0c4e0fda86ac21d0c5e090c1fb832109d61bd2869c28501fd434674e8ea500b23abc86387ff10f61d9484b50cf900e429412050cd9d56432e3958eb0a193012406e50c78c5613c41fb50c585463f3a861c1d30141430643d884f0c8d42fe10e87b3048242f614280faa1770c841b850b98c4606ac85bc085216b1dbc3f590b390b2191a858cf91100142be3f58808a15b1374855c30d02c542a61e88eb0a14f1bd431c8fdea14b21043dd50a38332074c0e68ea51c8213cc090907ca14315d4238509f881a191a84ed0810e563aba284c50d0a1215fa84dcff7109d426619e8eaea12f06ec0435095851a0902291c5f10db9133e30484cf07d5148629085730a45424e03c8faca123152c847c4c10a3d423626883eaa117014c704508980c6103427d9087a0f241ec0c0508580aa420e0c0800501094206196906ca0ff1c1c3808e9b061a3ab283ec3f702fe41ee82c880494bf06ac2798a5ea0f318ac27d83f6a0ef21043b65075839241ce034809e869f18fc0368402869b0d341bf834ea067010c0809032a0e3016c0fa817ea0df18443264feb84363faa836c21d20b941ae10e828b048203a4834c7b720cf21c43c150658a22100a831c01500220632830c011031d417e10e8241202e021282ec62300c2090a1fec3dd07f9416e10e8121033e0c8c12181810f7241664338796a0af110c050431f80e6100218dc31f06f20c6a82ac5970b5e172a7c7c0791f1d414e28783fca0a315ac0cac3c10e65035e02180990036035a0c8c195003a0642827c12d02b91b962cb85530b951b8637285e30dc141362cd84b520971d0c2e747c190da1f02824c6cf0da2306a823c0af01a5411636386dea0870efc1a350418bee00aa81fc12d031d40f639e85d0a0771fac42c4229843600e41358228a07304b40b150378caa19da81ac0af01e940ce05780d6a0631b1c371502f8e7e0f5a816c2210c82094a815c7410ba1174e1d183bd07ad17462e9856b0ba11f6e43b87daa05302bc06a46cb83ce0352261c4c30d95409e05780f684b3088c12c802aa01301648045025864a090a811c62f07e940860e48fd8a03f07440af501d844218f42fc501b843a068c196807f2033090c80bc0fd0ec9279e31e806b049d27264f389c90d9a271a4f3c6cf0da2279a80ac0830f531ea4809c87d0ecd1f2e43887caa023191c120900f81fa213a806c87b0f8d402e7fb8814a0130fd4803c083200b1ffc43d8764a00725b41028982903f21dc40f500183ea26327ffc21d0f661ffc12186e907ed3ff60f48037018d3fee10d8f8d04593fe61d783c890eb2214386875d8eba21d27fbc87b0ffd3fd62b8857d08e53fce10d8228959f2b3c541820713e138e60d781a3037238e24afc9570406257a7f8c1f513053fbe300841f07d13fb60f489f69fd70bcc301803d04553fa605880f481bb04b40af40d981b2004c06e4fe78b3a11ca7f2c5b30de61cca7f1c39d0cc61c6a7f0c3bd0b621d043998639074a166c394865502cd3f7e2d887411fbb0ef439a4fdb905a1e7a2d0c5a10e51059e39387290d8e18542fc416182c200540b343db8016001423380c087b3087c0238619061608e2051c3db06ee0f62050c0a3002202827ecc06901411d4600787510e9d3f5e32c84589f0301dc7eb42cd859a3e027ebc3dd0a3218fc2024fd587861cda7e9c60304513f461108fd08eb70f743ad4fd1867209423c8c7af02921d5e3ab87909f9f088431b824e9da318fc363833d0de93b3e7678ecb0dfe3b42767c7070dfa3b3a7e6c2e506913f2e09681929f7b0f747de4fc990fa1e32431c87b10c53f1e64d857e9f8b21043fd4fc390fa1ea27e0c6c70de93efe177836c9f7b144421883fe9f7710cc3d8c6351f6d1d6e288843108050a7e3ad87b08167079c059429b853e0a6c1c54f999f320faa7dcc3dd07fd3ede1ee84009f6b190c15a4fad87ba3eb27d9c37b0571169e2d385ad17b53ec601181969f5f190439b4fad8c8610027d5c64104a104c6098818c9f5304b40c64fa782a6055c0154fa58b3a138a7d1c3dd08093e861ee864308093e7e110864304a53e763fb877790e21dda7cdc78f0299203e446880e9f3305343fc8f9790ce1e3a42fc87110bd3e562cd8aec9f271b1c36e47d78b3211ca3b1c7630fad0ea62cd83a90e513e4643e87f49f1f190c12848258002181433383e910be21c43fb4813911a20923afc75f102520b63ae88288fbb20b442487dc9f1b1fec42087ae90671fd443e88329f171fd443e88509f13079c07b4f878d9e0e6438c4f858fa621dc4424f8384ae0ad23b0c76111113e061d183d29eef0e5c7bb4f7f86d21e627bec223044a0e2a7bdc25704fd3d963888f649ef3019c04e801301ed3dde38885950d9e1c627bacf6907913dce1ef83e10afd3dc636386e09edf14b425f84d69edb0b947b5c257074e0e2a7b4c8810fd93d9e170832e9ecb165438c484b8f4e03f643d87b281f703ec00d80fc8fdf1d8c3f7474d8e9a212c2ee47c590da1f127b1c12d0055220644188808f3b22343ce479987420f4a3b0c7610f31) (ReplayFast.packedGroup 6 0x39048628dd0801b003473681c7013e01140219144801b003474a862f00ca1b0c6e890ed013e01148a2ce411ba207a44f850ed83a607347528e4109e6048401b81e907ee200443e878d09a2052a361c0430202027c704862b83ea428a006c2210c6e3f44128864d20de39b4190833b0bf6183c75680631d5e3aa4361862b09f641e4400880510fa219c4268797030200348768eb0858f3a6c16391450332027c02281b11c81451622181bd1d49443e85283f6858f443c163514180ca04340838dd11c12029c246829722770fd489ac0ed0f9f419c40142c79d361f3c1638e6d2276110c7529141220a374489a81c11c82450e0f4896ca28344ec2218ea51ba2025c8829135916622c438286ff1d623ab475786110d8e18cc89a85f90ff61a8c32788411d522184134846b0ccd44ee89d89a50122288289bc6f91d5944d601d83e907d611ac263911d8cb63aa2862c1e912ed0b1e74d8e9d02d2018c1638e950c5e0c8c26f84431d4a13cc88e83f689bf440c74d8e97078e2e5489b8b9a858f3a7403187cf1ba23a6c110863704a2093c19082c708863a9427991351c82110c7528dd10e0a1bfc7568eaf1d62184436384df0d621a8c74b8ea908f609a42358b7704ae09f2163c03b0c6e088412782850c9a183c754846b07d21fec3f9884110f61f343ff90c51d2e09a41e382c68f9f3a7474d87cf1d2a0874032862f1d621ac434b8e971d560f1c146913f84820b24806d00d0f6544ee83a913b1d4a3abc382863320de3ab289ec73f014544de1dc834706f20f4a3e7c043044218dc12887cf1cda0d14757913b088644da89dd075226f1bfc75247cf8c6e0884127828500c644dc2218ea509e63ac43588e97078e0b243e787eb10120fdc89cc62721c144de4d281011c1207d45865135807e134409083eb03021fcc899c87b0f2544c61918242a25f123433e511589ba4452896c513067a0642895c29d071543168628fce8113087404451298ca2199a893c121030144960248f62a0cb18d41ee843720c9448e1508fcea24317b42f7802a81f30a1407c511f865a41e488ed0d5214b429440345158a2a15fa88dc0850062390288cc62f06420cf486a8e6d0f7a13cc3f5880907ed43d626a8eaca18b431487a8eab0c4e0fd288bc5b30e690016753910f0009094e1298ea8a22b18247565113a00a021a888c059218d443e12986051d5144360dd8086a21706ac3159082a21308841285107a0260202882ce9722071ac4758508380b213cc1fb87ff100a21ec43387650f2e420a854d0a906e1440634d8eaaa1ff0c3487ec1af1c81409601180da811318b48124087810e000404450fb86760942818c4eb09e639b4330c1c31f95001675382530009196e363871f0db9094e3518eb0800b3a9c754825321ce3a940028e9500ae196c74d90d10ece21f43fa9031006a0fac1f484cf09a21984263846b1d5a39047578dd1061a0cb40248e6d038640e2818c057043a1d9c3b6887d10821fd43dd82430c5a3abc330c03507d6133c26890311d5a0c34720465ba1ce3a9402b81bf010e1d9c43e87f50eda21043dd80570dfe3ac4757865b06420c8c87d85191cd9196e10e82430c524362002cea921ce3a9431a82210cb63a6c7e88e6d04a2093c02a81ab06420cec14280871d5e1d9c3b7876d0eca13d443e87eb108221ec3fa886b0f9a1e4c0c080051d621ac474b8697058a3aac1f486610c4a19ea32dc2210cb63e3a87dc6350dea1b1c87c8eaca027404c3fa50f9806a133a818c03507d6133c2638ead0c2240c232dc32121ce3a940df82210c6a0f7437f87051d623abc756834506820d0c30886c71cda17e402a80870ece1d9443e887b0fea1e4c32d8181006a43e232dc6c719a6048472084df1f46145428b857f0cb60e2c18887230dbd137e26f87210db943e629683eaa1ef0874316832d0485439e31a909787ba10dc20042539d523a9c74e8059212e00d4041876f0eda1fac42088090f76094c19090d51d2a439c74d833b06723abc83c8e6ca1cf3a9c02c803501061dbc3f5880921ce39b483c8eaf21ee189c86650f780b23a9c01a80830eda21043dd82530642435474a87cd20123a9c31b8221049e0a1487a90f31d2d43d686282a11d56123470450f3878e0b22873c059006a020c3b688410f76094c19090d51d2a1f343b787eb10d6439c757862b201243cc75850eda1da1772879c6b11d2e0f1c87786971d5612341658e0904d203fc0578dd0a1db194434b8eaaa1ab0874317824284a7016401a80830eda21043dd876f0fd621ac404876710fa1d3c8768e6d20f23abc1298e95043a18bc86a824307ee090474b8177050a0a2c0078e09014a03fa876c76f0fd621ac3b3887d109a1d9443d90eca1e318dc7e850eda1da3abc3158fff1d2a088431b8250a1df0a1416450ed8c66439c2898e950dea087431786c10bba194486650eb898e0faa874c17d001e029407180ff1c11094e31b822104a5439e31b8221068a094e12982851d621cac75586510c4e19ea872c3f721b713ac0c850d1806a020a80cc21d03520c8c80c8086a12f3a7402c8ea91d4a436c74d90971d2a088431b8fd104a239b419d81ab1d5e021c80290c6a12f3a9474e90d100b2439474b909721ab18cc317821d0ece1dbc3b6887d0fd6210434d884d10121eec75590d50ca21b042ee50e58c5e)) (q (ReplayFast.packedGroup 6 0x41bc30782a906823ab475484c5008a010c720831b1ba209f443482f708d609a45e28bc709bf167423d44c59d4e183c7548ead0bca3a5c74d8005080e334c04e809f020203c40e78dd104fa00ac720831b04d204cc43482f7098a2f1a071c005081e3602002cea7000a038c0398e0900da360403b8e6d00f23a540288021220a137c75281ab010e1db442087bb21ba18a487044dfa20a10dc31a90d10eda21043dd90dd0c5a414c7574305843a0a2c04390170479038e00280511d4e3a7426f80e300d201ac0338e6d1d2a3824317862b060a25a475284f307ee2014433879703ea069c0c18321215125a64b49056860b01ac74a80671c123a5c145862f00d239b402883051d4a069c50843059d2e382473681f5051618bc315821d088628240cd8e4113120914190836f06e20c14851c3bd205d26263da87bd0f6e21f43f588710fea20243c183f701d213ac001910f0abd0536268803f0299038e753800509be36040718e951d3a18bc4c490a3228e3a5c037805121520c84704862f043a440412287bd0fd6202489c51019c120a5c880514780de382402890dd0f6621ec3b290d0a27305fc880510b9d56194475450dd843a4372851cd811cda068c85150f5810e3602851cd81006a038c73689891d3a3a54317805101021dbc3b687eb108220243dd83f700a2435484cc17b13fd26260cc8e9d1b02137c028898900de072c0e18e091d4a390401880810ede1fac40490c7228d262674e80e31d2a360426f80511cda26246c08e9d0c5e3a9427983f70ffe21ec3b28199010d26260cc803513120212843c7bd0fd621ac33d498983a2390401a8e6d0c5e1d9c3b7876d10fa1fac42087f510121eec83c83f71d5e13ac31990d506423f048628eac90d3184487a40e39b02137c028801f00ea01c443480e285ff123489a817e81c701d473681a309be00d40388e0900ea39b431b8e9d00a2007c66980810ede1fac404907902fe3abc755833b06de0dc412683a107760aac1c582ff05d2390437a84eb01c521a674e8e6d1b0238248438ea5033218dc434811b13120c841268285227228424c4ce6d1c1207d48858eaf06762622071c0310242038c0405087833218dc01a81d11c820484040876f01c61fac27d88091d5e05fc19d8eab0d16093226fce9d210e01ac74a862f1d3601a47368051213201ac03484431d2a3a6c736832309bd426675284f32131421e74e8d811d360144851807500de3a547048035037218bc84350a3806a3a6c0288e6d2146452474a50a38352428a8a4ce9b1cda06a401a805100e23824040876f0fd6202483c914782fe44568668eaea21f4454875417f8c4e12341fa40e38eca21ec3c9876f0fd620243b3887d0e9e0fdc0bf83f30bb6038c0075087a0be0a2c14b91011d2d420e27d8327210d21a627986370d4e1a6c7548eab0c4e1234328908307ee0c84403824d10820a14434867ca1db39b470481f50236260a862c609216313541f550af9c823a6c756831b05ee13545c650a3810a405c4b15099a21e258e19190d4801b073c022809a800b00146c08ea7001a20c61ee8635087610023c6c2211f1d13a6022809889cb13942b684e8858f07d4704400d9d3a00146c08ea7058e00340cc878d1cda43c474a896308863a944188099008a06cc72048318c5e01940cc809303663904096883107ee200443e87f52132374401d84cf1d5a0c34827509980ca04340808e971c120a2c857818c92c71e34736819921e23a5404f80150c5e01944b183f7100e21043dd90310642418a818c06521a925a631790b092c713ac0c7478d8f1a110c0d38ea48f1b066404f80450d87066c720400d9d4e00146c082c71d3a00342218ea50d861e340e38099002a01140218e411ba213444b3883112d21304271859d12c611ac129483189d613c484c81928f1b3a940028d811d3a39b403184f32062087431783f7100221f43fa874f0f1a20c404c802d008a010c7208dd102421344007814b01720f9a418c4f300c60fdc3ff887b1062200443e878d039a428c7208121007e13440a582050a8940c674e8ea51cda13cc0318ea7000a360474a90c5044218dc12881cd06420cec7208eaf0242421a361cea7000a360474e82c7001a110c75280970d8643b48788e950c5e40c474b90b1a2824402818d0f11d2a18bc0328dd10076451c1b782ef22920c348188ead07ee42c426751498c5e01946e8803b1c8213440f4814f0f1e219c40290e4a28f019487190aea1db3a9c0028d811d3a0b1c00686c31ba200ec049809708863a94736806309e6431431783f71002201443e88670fea1e343cb84cf1d5a436c720830d06de0c840c0811f02b9436e01d812109a207a40a550c59d3a3a9473684f31d4e3a54110863704a20cec2908a288d873a74163800d012e110c752810d02023a5c704805f0d863a54317828b142239b486290af06de0bbc86d8fa91c81436e02f803f09a2133c75690db07ee20043ff880310fa21ec438878d10621e0c0a6814f0a8a002c10280e8a1b713ac2788eaf0c663f02857c62f043a0c8419e82451d5e1ef485790c6a18b18bc10e8e0900be1fec3f9884110f61eec3ff824507ee0c8486d4a1180be13cc0fa83f720fa200c00588710f0603a2361ce091d4a3a7411086371fa20944736833b09e607d42908a10801b003404e80450086) (ReplayFast.packedGroup 6 0x20442888e6d00aa00142878eaf0c3e42ee30090bb0c8d204675288111d3607440568d81000a437c0d18e6d00ee04b40c9832106720cf474a8eaf043a188c02b82430f7a1fac42c905b0abe137487dc6f71d590a1e00286230eda21043dd87cd050d437e75288111d3607440568d811162437c877c05700aa3a5473690ed86723e3a86fcd81015a3a944088e9b03a2288415f90bb20b63abc31f87cd02362562868c62321b920460568ea5000a42fc40880ad21a201dc81f50d1815a001415f86fd1d5e18fc3e690ec902302b47528d81000a0afc0e28e6d21da20443e690bf8a1e1cb2408c0550c36190c80c8e948f9b01cc7d146578c02136e30e8646815b02b47524287a1ba3822056c4db1cda02b474d82871d2a3a746c08059000a106c8688059000a106c310876510f63ffc8878eae815b360474e80ad000a19142248005083606e451042879d3a02b46c08059000a106c3108221050e3a6c32b84eb07ee201c42087cd102239b403a833906e2092c1e290ee9023001474e86211b02106c02c865709d60fdc0d18bc48ee3190487d4657850e3a6c74e8d8109b6437c73644db9b02068c74e80ad1b02001420d864508922882143ce9d1b020164002841b0c420a1c27583f703722f12143ce9d000a360420d864508921362056cd8100b2001420d8621057e33440cc8bc507ee0fd42d486570ece1dbc3b6876510fa1fac420887b0e9e21643dd84db1d2a087412090dd051a0a1c704911d1d3607440e58e411cda42fc0188121023a003c05a8455092202b440888830ee1447610e8241051a3aac04490cb1d5d136e002862107ee13ac26d8e9b039639b427d8eaf2217190419d91039f82440a26dc0050c420fdc27584d90aae136c396c6fd1d5d195e0cc80050836021a26dc0050c8e1c0c2fd85fd1d5a447475844d984420afc002864519a6243c38186fd1d5a3abc75886c70c821cb439586b90e7a18542ad85f909b2136c32b857ea1c3390401881af0109437e86f8339039601d487051039d5a43962ff8646a1c3064c09690fca1bf0164002841b0c420ce40e58bc521c942ee01a90a990ae4196420876d0105416e0028601080e40ee30f86469d4f40ec3b74bc5800a106c889486990f61d94043486589ba158c3a186e090c304840d08180909b07348544517a02e01fa28ac5170a291e1e3b682c510821f323b5c6350d83101c7db464f80ee41922eec3dd00ee146420144c580c2416a200c63501c70f74200400581c63a9c31a8005080e0f74262840180da1002262c4c51d2a360402b80e30bba01dc73680350c9e3abc316901a8c9f001475384251d4a038c31a83dd080e414a2eec0e3000a101c3d88ea6898b3a9c071863507ba001420380790801038e07180511d3a3a9c3b58d8100d201ac0338e6d1d2a382410e862f0bba18c43198eab1d5e0a5c24684fb065a13122eec0051d4e1dac6c085dd1d3a102c75281d320ae193c74b86c105ba42ea327c76b1b023a9c0028e9d080e19343078ea901c6019c704806b1d2a01a4736805121c20a2c317821d091a193c432886b10e21fac40187b70f0e0fe4122817b01dd177674e80e30ed636040358e950c5e019c70480691cda01447538e9b12c61ef43f588090bba18c43198eab1d5e123427d83f88bbb038c3b58d8100d239b40358e951d360c8c36085dd1d2d1b0674e80e30ed636040358e950c5e08740338e0900a23a9c34d86a71d563aa414b8651048a2f1489745dd81c61dac6c0806b1d2a01a47368e9b1d3a18bc0338e0900a2258c3de87eb1012177475784fb07f2123475590df1d4d177607180511d3a1dac6c080691cda01ac74a89630f7a1fac43580671c120a2c3178ea70bba183c75490cd0c9f1234328867c8bbb038c3b58d8100a23a740348e6d00d63a544b187bd0fd621ac3da887d109a019c704828b0c5e087400f80211d4e193c36086c71d5a18242ee8eb10d2e1a8c885464f8bf2193c89790e08ed71dac74e485d90fa2172262c245214a0fe2071ce9d000a1314071840b1d49038e43080e28eff21ec3bf4861a2063a9a129c87110c9038e00284071d4e3a5c07181d32202027c720801500863744430861b0c6e18c43198e951d563abc10e828d10d201947369137048a1ed443e885d04a644a6134860508d644a289bc321031921a610e806302420cb427d82450f72219c3cb819b0301218600284071d4e19342fd860f1d5209a423588690ff6210443086670ca24382806d00d058944b614282c4a21f072c89650e3804603fa262ce9d1d4e440c75384c51d2a18bc0328e9b1d2e0f1c8719105843a44fa880c1cf2153011404f4bc58f7a1fac43548698bf621a401f83ec965b1cf4508c5b10b9d2626134846b018525a6005817c89bf1ce475844c589be131475244df88160012262cea722063a6c75389691cda131475386371d360014203876b1b021934837860f1d5a3aa44c4809f008a010c720831b1ba221a417b846b033e291426f8a4093133ab47368e091d2e3a6c0e78e41063607d41e382f7227a2cb2262cea71d3613144b4c9691d5e2624308913693133a9c31b8005080e19323f2c88d0fca0dd24b4cea70c6e08841a28250898b3a9c31b8e9b000a101c2628eaf20de44da3b5c40f000916763cb88670ed5131674b8ea70c6e088474d8005080e038c326824f04a2))) (q (q (ReplayFast.packedGroup 6 0xdbc1b883a106020eec1c582a9058d137e056806b080a074c11083390496094431e81910a1a3f5217bc2f7178913663838ea485ef001474e840d0a4e3a6c72080051d3a188466a8cd105ee180437e84d90c8d134e01f87b50f7a21f43f587f51012134a26cc03f10a2213c43e887b0fea1ffc269c3e907d60fdc1fa84d3099616a4229856910521402193c221068a3eaa17bce9b1c823a74056812121063abc42c8e9500d60bdc74e86410442094412783210542196c704880503ea219c3cb817c85ef39040908e9b000a3a5c42c8e95044213645108601064e3abc320885504a2219c19083430f2e1f8c0be83c7143e0d841e983a507420bdc4f58ead040a3dc42a98a2a89b33a6c0028e9710b23a5411083c70dfa3abc32084d904a2155c1908601215e215443387e306c20bbc26f86e089b3001474d8e97078e2e6c110864104a213641a1854b0e060f4c7bf8ead074a1b82840d09b0c8d2166002862121fe1ef43f588590c02427a193c32721112156002862110aa191a829c33900ea3ea2754c33903213606110833b0c8209323b8c6fb1d4910161108770815b3604002842701590a6e31f9052815b36047548e9500ae3aa474a8405015a0a6c7528d81000a1bec75785191cda180401a90b89d531014865829b22163a923b6c6012119101605684eb05363a946c08005080a3a72056d0cb05363a940568e971b02001437d87011d5e3ab47588f8f1d2a188c02b876d1cda0cf47e0872b0c7e3aac74e90cf1c1201bc3308e411f961dbc3f588590c8e17f43558ea88edb001437d8eaf0e023ab47c78e9500ae06ac82d80051f1e3a54311876f0eda1fac42088090f7641b41908fc10c7e437c74e4f8f8c820cec7e04bc5978a3a92514c2a120691c8e03c8fa0825f04bc2bf429b800a360485f84eb1452143c75785111cda1bf474d80ad1d2e334c37b8eb11d5a0a6c74a9081065a1ecc3dc887b10ce1d943cb81a321090a6e1e8822100f2190c7c7824f06620a6c183872306e6152c37050bf9452360486590bf2236440c73690cb1b02001487a8eaf0dee3ab487081cb21fb13741868160a1eb446c51491031cda01dc8658d81067a43f487a511b800a1dbc88d87eb1d2a21643119094a207360488181a321e9440e51480050ede1db43f5884110b21eec88d8e950c4642048368eaf064218fc881511b8ede1fac42c90cb145200141108f8f06763abc88ac6012075432e74d90cb2239444e10e8242a1ff08743119130a1971dbc3f58859000a1bf475790cb0cae3aaa514cd811d3a016489780050c4228a427583f70ffe21ec3b29115100e21043dd80ad1d2e444c28990f51d5e1bdc7568eb107a244dc74a821d04860c8487f836ca22739b46c08e9d145213ac0d180050c42360402c911307ed44560cc81d1223528a674e912f145239b40e591151d5e360402c80050c4202b474b86450dee3ac475683d1226e3a547ff887b0eca43d40d78e4109ba11242af513786720dc2514d1151d5e3a748978d8100b241e427d87ff10f61d940d18085145200c40e88e40a22b3a7488a910f225d43f633090fca19f08740bf8297219d445674e8e6d1b02068c88a90f4a25f445474d911d9b0206e487a5115800a18843b790ed8fd6216484ac0052117180432344f1868a13c282dc0350109196e15082a31c1205fc75544f1800a1c0c37a86c71d590a1e30a865a815b36040568287212a416c736800509d613c474e851921dd416e00284eb09e23a748858e95217e10bc0d58087000a188c10e876d10821eec1209081051a4452435d0ef000919ee4358859000a3ac43958eab0c3a19ec2eb8646978b422c00244f1800a10bc202c62100b20fdc0dd8bc4850f00146c080ad085e13c484a90bf080a39b403b88691d2a0a1c3d9887b0eca3f2c7208661067a43ba434c22121d9101685f8005085e06ac8858e95050e21a43d94287800a188c1ee828720b61012885c00504423e3c19d90ef8df63aba7e5c03114bf06dc04244f1800a3604056842f0a4e191474e844d0c42016484a8a5f1d2a08745d684f309e239b4757833d1f96390401881b7010a1dbc3b687eb108221643dd8241051a3aac31c91029f9700142178bad09e23abc2798e6d067a43bc0c84a5f80b20014310842f14be390401881b7010a2f143b790c70fd63abc42c910a94bf001421790ef14be39b403a83391f9543be02c80050c4210bc0cc81c3178a39b486fc4f307ed425600280ad21171c1c74d505b8c8618ec74a8eab1023087484a40ad9b02001421380ac850f001403c80731d2a434470440ad815a3a946c0800510223904018908b1d3642fc14384eb0a1e14447578e6d033a0484042876d0eca416c420887b121a1eec3c9908103023a541908f8e850f360405688111c82422c74d8031035e0a1a85fc05721de088474a505ba0b61dba143c0ad1b0242fc4588a2121de0214143876f1d5e416e3f5885920b50a1e1438084a17f02b47528d81000a0afc0e58e6d00aa021c3b7876d0fd6210442c87bb050e3abc82d9081134a3a5408d86430f990a1e31f82871d2a088419d8f8ea1173a9400290bf036a437c7368087225e3abc31f911d0f9a422a897c6fd0009447631f82871d2a08841a28f8ea1bf001439681b50062015404283dd0c7e0a1c74a8079080920a64148877107120460568ea51b02) (ReplayFast.packedGroup 6 0x39b474a824503d63904055811f05ee3a920f6c0610162001405681390c02101c311806d015607ac720811f1d4a08743238851109e21f443d87f50f66090414280ff015a01140028601004602bc6e8803b07d6133c26390ab1d5907ae09c811f1d4a001420381930ff6210442b814b8c02188c32340ab800a018405880ad0272101c08f8ea500da087466a8cd1039a025c720812109a2064c01f87f30ff221ec433874b0f261e3c007814b014a07b40f580ab01ee3822055c06103ea41c405580a902fa13bc276832906560c062b4837506d620f216fc4230ed904e603080b1023e3a94056806d1f6e001431f90ee823f02b403080b1000a04e40e98eaf023e1bdc756819b21fa390208fc0ad00c202c409c8eaf065a074c002906d0f72219c3cb82df0302047c0908e41008a42b487d42df815a10e403683dd09d60ffa122c0051d3613647368e951d36001403080b1015a04e439640e181c22f120c9c03f0ed9038673680ad016201b400280e1087204e4757861f0326074c1638eab048a3a543b88e97218644040868e4103364512163c439053b01b4128c63b1f6d091621c806d1f59064e00280ad016204e475786fd1d3504e621c83dd0a1e0d3a058c0051d3a103416380b103323a74056800503263a6c09c8ea50df63abc75882a5067a3e6474a413983263a6c16380051d3a188405682511d2e443c75782451d623a5426f81931d3600140588199058e094474b910f1d5e1bdc75680ad1d620f441b9830706e20ccc19b82451d2a087416f8e4101c201a474e8099053a010c34f8e091ba23aac0bf80a7100221f409c425181c2001474e862106863abc1228e9521823ffa122c2c703263a6c16f8e41015a001437b8ead007e3ac40708069016206646698221048a0ce4400837106de092c128887d07960f3c18085eb0bda177c2f487f507160fac1f4825b0322131c22d86dd08b21c84284434381c2064c74d80051d3a188405682a510523a520c9c2c702d202c40028e9d0c42335466887070dfa0d6475280e105023a540c990d509a63902140c0050e0e0a0475242c7816239b416386c2853b02b40338cd307160a747f442c78162066474e800506863a5c17b8ea5081a0b1a17bc0050e0e41fc74d82f71d610b1e1a18e97015a011473680b10332001474e8621058e3a5488f8eaf1d6218ac8a090d88c5739b474e80ad0132019c34f8e091d5607d42468990858f0d0c74b80ad008a39b405881991d3a088403582c710060264438810d020e1e0c6e88e09014e07d407480eb050a12344f38eaa86873a74002840d1cda00143158e950c023a741a18eb08c5702b40588199000a18ac74d82a51d5e1bdc37d8ead21fa3a92315c0051d3a18843838ea50fc60b1e74e82c7048a3a6a09cc03f0fea1d3c1f58139001d175e1df8f6c89e31f2c164436b90921fa2122c0ad054a3abc0588199000a3a7431083f720f213ac7548e6c81633a7405680050162091475284170e0e1bec74d8eaf1d6207341528e9522323e62122ce9d000a103412242a580d61012122c0b101c202b40e78045000a3a7431082a51d2a08740c98e9b05be39b488f8eaf1d620d0c74b83d106e20c84278809900ce38242eb880710821eec122829706d5175e0bf90d889e3001431080ad09bf45041b5c69f1d550d0e00286210ee23aac84e885906831fac3de42f787a20dca16fc0ad039e01140028069025a42b475686f71d5e0cf42898660832703840028621032639b432d90fe8327038405681cf000a1884034812d2182064a152c0ad0162073c0228e9d000a01ac1528e6d05be3a6c2028eaf0dee3ab426e830d06de058c190811f21110b7e05880e1000a3a743109081058f001437e8eaf0c821c0c75686c709ba3ac4056806b0442073c3108cd307ee435c275834306821574395873b1d563dc40bf83111c120e2c154824e854b001426f8e9b05031bf475786410a2613c2121c56d0a35064e10e87b30ffe090c1fb832109d6064a070c601000902c60028e9d0c4202b46698e4105ee0b1c74a80e1082e1bec3808eaf1d5a3ac4430872b1f323aac0e385d71cda3a5c31583d11c120dac0338107060e0c0405882a5225502c607a82df206a02c4355828090c3001420b862106420cf473684f310c241ec1fb4f99800a1cac75585d71d2e0f441b845d7843a188414687710482175c843450d83d20302070ce9d000a103417b8ea5058e3a547208e9d0a1a03847364855820e03da070c0ad007e04840e980050c42215474b80e1213241f40fa8959020e3822070c0050c021884070864690b3001431090b290ab447c75780050c421804414d0cd0ee308743b8450d815a3a940e98e41000a01a4300803f0a1a3ab437b84d51d5e0fac19e85130ff20dbc0c9886705de047c7cd450d9c820014310850d07ee1f8e403884110ae4252286c0ad1d4a00fc002860100d2074c275850d06421ba41b7837103263abc177811f0d8e429c2ae84c71f31143610e80050c4214341214771851a404232dd00f0c8d1436002862121da1ef2070c21d000a18840568851109e21f443d874f0f261ecc3ff800f02fa09141fa80e1050a43a40338e08858f0bdc00280ad00d6101475787711d3a001420680ad05ee074c03584051d5e088472080051d3a188466986f71d5a137c736812109f641f484483210496)) (q (ReplayFast.packedGroup 6 0x1fca7ffc5c71ec13fa61a6887a9fcb1c0c7ae4a299fca3adc0338043020e02742038a291e823a747f18ed30c3607b27f2c0670086041c04e840714523d0413882370bbe07b474e8ed29453041c0338043145202727f1c0410c06191c4288f911f860fa47f9845b04c240ca514c0af020e019c0218435087e3ca47a98fe101f228a47694fe1820e019c3f981931cd602647ecc7071faf07347864fd38e0e3d4a74ec6231fa23ef40578101013a02648458851109e3e4407e80f91e5210e47a981931cd607340e08f0d1d3a3a3a7e8c0431f7b21846fe4fab9bfa3e7e23a8467134d0f6e7a98e3510b63bb41ed8f9d8e0e3c321edce3507b6071c04b88679fe23a3a42dc62310b50f6e7a98f41048a37f423a85bb10ce119c4108a2317661fdc2e8877707a20f6c1068b9c9f370f647ccc7011eb911ee02b8fca88eb11d42b7847a9f2b18bc032828d08fe1fd2756c03f1d5903e6317806501fa03e412047eb85621faa430c86110413e2e090819f02f921ae03190de902f13cc4d648158076119c2518817102a3e447fb886a9f0f017c0bf829122693dc617283149edb190412749e584ba17e2077c05b01dd203640689e49ecb21f44104ed18c0a029c01d826901863e741f440ef83ea03ba758c4651fdd3abe2dd8838894b16ec2524839890220e2756c4d107cd3aae01f80a708ce1432754c3c10715219e02e821d10cd3a962cd87249d3b018487f481b861a13823adc1f51321030625080c10eb6206a74dc63b1f453a5e2cb84e290170174405485b90b621020bac1750ea13a5684083f49c833fdc7204e6d8b3211c2720c84f2115219e053803b10cd208601d8820944328845d6816f161938263008770944b06945124e078aea173a6e8c28b0ff52816319864c93b307d450248399072134a41ac3231069272e4e5817b13b13356268884899a707d45884cd180d602725e2c2eb0265295e3a283d690cf219c41049e787ea1f3e3e780ea92c717541f4488d8aea172a441c06b0fe121f636287f690f70c8c5ca487780da3ee2438c06d0fb121be667857e801f4164007486d88ce0fa2435c3e90baa0fd2433c4df0fe521867c5908a90b7403c8454859907205fa41dc621090220ea424d08b0c0200fc42888479f220faa420c05d21a120fe3118240907b20e41e543078c760c1a41dc3f51073402c252483780ba0a2c120906901dd20d61e590a5206120a6240828b014e18bc3fd482188ce3fba3fac7f5079520662dd8bae901b1ac42e8480b89a618bc14587f4900f1d0405147ff8b32173a3fdc0ed20d209023fac809068209023f8c2a30fd718f412747e982923e5c00747e794ae284c10189fa8fc718bc88247df8c860c1a3ecc635060d1f4e02a901a8f7b017483547b980ae417a3b8c6230ee11ece31390ce8f4b06cc86d411f80e2047a122c04304891e8e02990d08f43015c86e479b80ca447a3cbc06512c51e4e10d8fd28f1f1c447f147899fc23f7a38ec7110e3908b610d822c8457086c11541f383c207ca0ffc1e303fd08f610e823c84830874120423f843a08fa3c2c7111f0d1c6638887188e371c4438d41938846064a095c7f102551e0e3f887de8efb1fc43d0477b8fe21e6a284c8490a111dd642488468edf2124410476d9092203226cc7eb09b11d6e3f5877c8eb31fac3b747559082201a3a9c8410f091d3e420877a8e9721b4405472d90ee1f4a277c88309dd19ee446867a8ca7223432945dd911a1772390c88d0fb11bde43387a48d8b21c440c46c390e21e8a355c87d0ee9137e43d84de8cf721bc362465390b6194a2b4c83f0ad1198641c85688c5720ec2b445dd906a15a2284c83d0ad113be41b856886eb1f9c1ba412b8f1204aa007c755001d13b63a9800e89bf1d2c00744d98eb2003a269c62f00ca12041fa44598c760ff20bfc05f02fd100e2a3905487ff074c82b434f87ba0d3a1e7c41922210c7e1ee831e8453181c11443cb80ca408a1b5c3df1fad0b361dd82cc869301dc7de434380ea3f4219bc0770eb50cce2cc8f9482670794099425f8446097a127c221049d0936110824c864f0f7c22c4239843e08e211ac21f046908de10f823684970884125430787ba100a176c22505d908ce10f823285ef0e7c7b242ad80ea0c9a152c63f0bb90a0603a90f084fb01c4891413187823f92058c0791f3d02b602f80651c0d02ae1c283810691001613e80051d3a02c40328e950442017c70480ad015601a466982811d360ce412582ad055204c41c5828386de0e841b842818156001474e80b100ca0a0474a427d800a3a7405880651d2a02ac05681c705023a6a08fc1070139001605680ab00d20f740028ea50872047a122c10d0131047e28883fe81c3071c7ec40058156001438386fb0e023a6c7578ead0a323b42055c0ad015601ac73680e100c63a743218fb7000a047c74d80ad1cda03840318e9d087213620f6c06b04420a8412740e1823e02b4055806b0162038432186c083d709f41bd8282823f07b4056811f1d4a02ac0358e6d00c607ac74e41ed815a047c75280ab00d602c40f5c643027310e47db411f815a02ac152886a815739b474a8245023e3a940d38e6d1d2a09140028623043a04e420386010156196c82e40ab9cda3a5412281ed1c1200140308139080e188c10e832d1d5e02ac74b828b04821ef43f5867a8157) (ReplayFast.packedGroup 6 0xde007840701ae3b4c03580a51c6a3d0401b8f53018202740508043039211d46fe8e8f08ce07d44c740c1806e3d4c06b8ed311063d6c0528e350906003c03581ed1cd604346fe841f08123aac7ab8f290ee63f3c327877f050a030201bc41d001f035c76988831eb601ac0528e35001e3ca402f817f091a20044018f9120ce04e46fe80a7006e3d0407682851f9e1f3a01bc0a51c6a044401b8f53087e02840e490011d1d00de06b8ed303da39ac09c8dfd006e029471a88831eb6003c794817f10023e4416f84c48273029471a80d71da6220c7ad800f1e5205fc4008f9100d607b47358043021a027409c8441087e3d5c0c98f528273003c05280d71da6220c7a0806b048a0434021809d1c6a3d6c794848d02fa04e474781c91ea611142dd880c8273029471a80d71da6220c7ad800f1e5205fc402905903da39ac090813882fb035c769806b014a38d44418f5b001e3ca40bf875510ae189c19091090c6e422c7ab41398332017c0fa817c801f035c76988831eb601ac0f68e6b014a38d4321878d049e0a140078dfd0086043404e8439087610d47a98f571e82064c24187f30efe1c1c7868339018303bc747400f81ae3b4c3c6832100d607b473580a51c6a029c01b80c1022210d43ef809d014213ac023819903163adc747821b00b60484007818081833d0406b8ed30c8601ac06085bb02723d4a060c1ed1cd607a40528e351e82035c76988831eb6120c01b80a708ce030206bc1ed1cd6029471a80d71ea60f44088810d1e8237f40d981e90b761284747887b03ea1de437b82148943029471a879507a204447a0810d1bfa035c7a981ed1cd607a42dd88391e5201a42508a9890f707b473583d1021a37f40528e3502223aac7a043d181ae3d4c3ca81ed1cd6029471a83d11eae00fc268887b088210ec7a08f2909a620047c883eb07ce17ec30684671d6e37f40238271046d21ee3ca89a4906b01a40e380988eaf10d41ed43d181ae3d4c7ce80a51c6a1e5406b83d11d6e3e6c7a943d18c4601743018647109e03f412082970ead08ee1e88f6081af1e540528e3503da39ac11d8439087e110c7948f411eae00fc24084d310023e447e18fef1042116c6fe810d10f620d406b49e384563ada41ac1d303923c3441a8e8e90f7098413887931d6d08ee3ca823b022204347a08dfd08ea21662338ba684771e5411d80a51c6a430c78680a103923a3c1a681f506462cea41ecfc3106321443234795880e20c47a0811101421e5475b860d080e20c47a08111107a430c78681ed1cd600fc179822b0f4e44cc0528e3500ba072474781f506463e2a3cac1ed1cd600fc20388311e82044441e90c31e1a029471a805d043a011c04e907500da3a3c7948121064607d42068f8b1eae1e543098751046e029c1388dfc907b3d4c41e84231ead20f641886b31e8110062008f289063107c7ab87ad8d623d820f6c7ad1e5201b402281ed1ea6073c3fcc439013d1eb60f68f53008a029471a805f0f5a04440868f411bfa120420488311da6220c3fc817f1eb520c60f68f530f5a04447a08409014a38d4240810d1bfa017c02284d30ff3029c40088031f22419c07581f51d1e41d422187cf90423d5a3d6c1ed1ea6073c02287cf1da61eb405047cf80d602623d6c0a51c6a101c02f87b30eaf3d6c34fc69f1ec107b602281ed1d1e01a40e08099014a38d402281ed1d1e07043ab8f2902223d042dd841109021eb4769888310b23d6a3d6c481082220f23abc0690a4e0264088810d1e8237f42dd809f09433d040528e35080e10ec7ab882108ce0f6c3fb8ed30d8a220c25084831eb513163598f5683db07b47a086b51ec107b602280a51c6a13147ab875703da3ca4036843b01391d5e0528e3503ea04346fe80a70eae3ca43c8c06d10611d5e02d8411090213cc3e783f2898b029471a81f500b6149c21484c5021a37f405387571e52120431089e68eaf1254052806d0eae3b4c32182d5049d1d5e03683db047605a44268fe91e1913160528e3503ea069c7ec895683db05a429383ef090213cc29089e2829f3eec79440e189d6131474740a581c2041c052802d008e01140218eb71cd637f4306814f080e10e4221843f1e523d5c7a086211fa1053e05090c3033207247868e8f05e607a40908791045503860838f5310f639ac0f68f5704fa3b4c01f84d1014a004c02380431d6e37f43068b97014206640708f0d05e608ac3d68f9703d2053a070c60d09a200fc10e80e11d1e048403087a50f161d5c7cb84df0f5e1fe47f980bb07d92e5e033840708760fac8078f28814b041c03380a483db07b47a948178a42205a0f6c87b1cd607b4514c42319a921ee0838067008a029604e84070149047e3838f56814b041c033901b014a3d5c13e8ed3013a10ec22084431e523d4c08f80af01f21fcc43d8e6b03823a3c29084f31fae0d4c1a68323172d21ee01f84d107ce0fac22d860d206609c475b411f9f563d02052d01b020e28a46fe803b03da3f847a981cf03a607247358f0d1d1e048408f8ed3069a087403090ff0f6a1d44052901110f5047e0f68fe11ea628a408f8fbd087e3d020f6c61b0c4607b47694fe194523f847de8f409fc33f84794810700ce10d404e4fe1a03618847f08ff710d63a3c0e38f9ca037041c0338098a023019c21f84391e823ca4410900f81f2)))) (q (q (q (ReplayFast.packedGroup 6 0x914769862f0c523ca414e8f5a848b00f4221861b0baa0d4c6a9806b044e44048378eb7008239ac18d8f5d034e0bcc26a8b8b0f5e2e342048fc51e520fb43ef849d0a8e2e3a0f8c03904ca3fca0f7c6971ec1069e01f82f30455053e221804720e9047e035847f09023d6c3f58e34807b354c7a9811f1d6e011c0a7806d05123d5c01e8ed30f1a069c321824f0bae07c20d3c2891eae047c75b80471ea607bc11c403d829e00f421a82891eae069c036824507b50d062b5851e807b053c036811f1d6e011c01e82390bbe3eda01ec00f1dda053c0368289023e3adc02381a7007a3edc321863b1da63d6c35c828d021e2dfc1a085df046d0d061d38f7a85131e440a741ad81a211d20d3c14f00da101c26284231ea5053e0a78f291ea6102c08f8eb7035a011c3098239074e069c01e800f1dda0a2471a80670202027c13f83811efe0d0478683c717350d066fe81a71e52047c75b8f530612071c7358e8f0a4207a42798ade8513354c08f8eb7044e3b4c0d680470c2608e41d381a7007a003c776828b05123d040878f7b16fd0a3e03481c7013d0a266a9811f1d6e089c7698f291d5e3d4a113c04700d6030210bc613046d06b608f8eb7008e3d4c11b86130c323e647ab41a79e52047c75b8047007a3d4c2038097035a3d04084810f088238d46fe8f57014e069c0f8c23703df18647cc41a78c4237f401d811f1d6e011c7a98261034e08e430c8f5d099e1fcc3fb8ff70eee21ac05f8e8f03d2413c73541a79bfa047c75b8f53001e0e9c13f838103de0f641848f5d1cd6139426a81a683df3bb478683d3037a0f1c50f41ad9e5200f404b808d080e047c75b80471ea6003c7768d53092a111406086131da608e40d68f0d101638d40808dfd08ea06f42338a22835b00f404b8407023e3adc7a983d906123d7473584e509aa182401f908d0fe63fdc2698e35020237f40d3c1b31fd9053e7ab811f1d6e3d4c3808f5d0e0e0f6478641398902100201bc0a704ca00e402d821b024207a401b412780b61dfc899896901d1047e7a9803d023e022c0a78f53024e39ac268803d023e025c020800f1dda07b41328dfd021e3d0409c8818824f047c0e6812682733d4c73584d11756165c27181298ae6172a08fc11f1d1e3d4c0948f41034e04e2094c11f1d1e089c01e8f53001e3bb40878dfd03d609940d38a16824f047c74780410c1a086c01e8f53001e3bb46a88d551e1a06b41a08f410212043c71a8dfd00b6029c0fa8265078e3fcc3d387ab0efe137c3bb86c301d603a40948127017e030c10b8453051e0a240f881ef0b6e0c021a0c11f1d1e3d4c78681ad007a003c776841d0272025c1e385bb1736201c5d74139823e3a3c01e800f0272040471a81f513fd04e624a82271dda37f40f5847504ca119c517411f807a3d4c0078eed00d2047c09c8dfd0202043c71a8f41083a0d0478683c7037a1bdc3f087791cd607041b047798082183484682f30eaf1ff414f822a86c3413c7d482ef06420d8237bc0410c1a3e447e1908d07d608ac73584c705de1bdc81c4341838e3d4c7a0841d00d20d0476988690502111404f4341801e3bb442d880b1eae3ca421d809e8273003c776811f00d201043068f5304ca3fcc3d78fc5027242341f58e6b098e070406e4139829e3d4a08fc227007a3d4c0078eed008a010c0488e6b1bfa07ac13281b3142d00f67a9800f1dda047c79483411d6e00f40168045008639ac6fe840b09a209940f6403d9ea6047c794840b1ea604e41a08eb70c1a3adc034803d0eae04b40208e6b0ef2423201eceb705de1e540e08e6b007a08ac3d78fc521191e5603480988eaf01a402087570ef31ff414f822b01321bde0e081c70ded1d5e02083eb098e134473581c102c51bde78682f31cd513b67c88830868304e47a9804706823d5c38388351e190d06023813900d23d4c0078eed013a20d42208f0d1e820f1c2dd89af2056268a08fc13900d23d4c0078eed023e00b4023804500863adc7358dfd09a209941a08265098a0f4621181ec8683101c0f6411f82723d4c1a08e3507ba01a408f8ed307a2101c21d84351eae3d0430086230c8e21844288dfd1f2202bc7f181931d6e39ac10f8f62898b1ec47ab411f80d2190c7db88691e1a10ec08f434182723d4c06f83d108763d5c1a08ed310d23e721e8c0690136071c78683d1023d128602e828b0c4644121e8c0690f6109ce1398232868301b42038756827304e40bece8f1fe238d209cc1391bfa010c7478f5300ce0274203817d1da601841228f2909e618bc1fb8809068240d41428240848b101c033843b086a3d5c74e8f4082fb019c09c8dfd0086027400787eb02fa3ca421d84350d7105f603387eb1eb604e46fe8043013a101c7478f531aa6018c279862707ee20043aa8f9110ae422c7ab80c11d6e183402083e908b640a209ccf5310ce38d409c817c83db18347f98f8d07d505f603380b5001e3bb404e80471d6e07ac13289b5029f1074211840b1e82053c7ab4139816a04e479484351f3e3d0209ccf531d1e0fbc40b40d7907a1e4a060c6370c260296884824f0472175c11b4037817e1ddc276400f801e00dc0528f5308461312052c0a51c6a003c20380d71da601ac01b8111013a010c6fe80a7008e3adc10d80a1033200b40f68e6b218607247868e8f05e607a402d81210fd1) (ReplayFast.packedGroup 6 0x18dc038824f050a0a048798f0c800303bc7ad800f1b7e354c03984451e8205f4000805500ae3a3c769864f04e63d4c21580870ece3e447e182c71d6e0304025804d1bfa00f473542c7888a3d040078dbf0c9e3d4c215822100e60f7437b867f1bfa39ac057912482fb03bc039876b1eb61eb4776800f1b7e05f47358031058e01fc3b280fd044e3b4c3b38fc31f2203bc2228f4100e6354c01e8dfd0cfe3adc02580c08cff003c6df80310c6a1834115908d05f23d4c7ae843720dd05f607784451e82003c6df867f006a05f233fc00f084236fa0bec7ad1dda3d6c07784451e8201cc0078dbf01061d9c3b287691f2203f43e586c5044e3b4c33f817d1bf919fe33f804d0dee3ada33fcd530dee030475b417d81de01cc057817d01fd06060c084eb1f45089e314881082fb01243d68eed01de0a141628261015e11147a0807301b6116c25387b10b7610dc7a940ef8f5a3bb47ad800f1b7e38d4148867f1e1a05f407e877f0d023b4c1408e8f01de120c2468f411e5201e47dd417d8cfe3c343fa800f1b7e014c3b2808300fe05f4794800f1b7e10947a9864f044d1fd60078dbf005a00cc0188eb71cd61f3e3098309047119fe0078dbf006a003c6df87ad1dda3d6c14880530ff21d947fb88630f9e3ca43fa867e8f9f05f40bf46818c521e8217ac2f50f9d19fe33f85d90d011fd67ad84830fea10cc7a047f9801e36fc041807f037e06a47a98e8f0c9e103c79447f5801e36fc3d68eed00a63d6c24687f51e523a3c3d881a900f201fc76987650c5203f43d047f5891a3ca43f4c0770f611f8630683e8888b18d422244c58c5200bc26247cf8c1608aa3cac1bb01091bde306886c8c13189c017847f201116de31a831e8ac306ec7a944f1850a1fd2276c59b0e51131614b84bd8106128680b8240893b10947a942899ea610f4326403d801e36fc01e82891e511116219831e880318d41edc4370c990b1e0078dbf033a06dc747864f1ea50a267dd87b11e8210dc2338ead1ea509ce0078dbf0502193c78681bf1ea509168588f5c844f068c747419f8c86093a01ec62700b200bc23f803d07e905f6007840f1b7d00fe029803e8273003c0d18dbe807f05fc01ed005010100de1818272801f00f401b800f1e5201b4021803f1e1a074c3fc400f806e010c01e803f1e1a074c00786210c5e3d5c7698443023f01ac04f400f806e010c01e803f1e1a074c0078eed023e3d5c22183ff021e040404f90751e8238d40358e8f090207d441b8ed2823f103401e800f1dda180408f806b1da6019c71a884101fa213c0708f41087e1eec3aa8051007e3c340e983f709d63ffc2b0411f806e010c01e803f1e1a074c04f8601006e00f40078eed080e10fc7a080e1023e213c76980fd00ca202c1208e35050a040481a40e18826191a01bc1391d1e37f401e803f1e1a074c0078eed01c23d0421f80a1021238d405381f5006e01b40358f291da618bc3de403781c23d0401e803f1e1a074c21f80a1021238d409c8e8f1bfa003c776884d013e39ac02380371d6d03866fe803d007e3c340e9819f01c2027c2038439088605f479440e19bfa003c77680471d6e07ac13280e0833f003c776805100da01ac0338f291da620a471a41399bfa00f409c8407087210fc2218f291e8205f67ab862110c104e66fe803d007601a401f8f0d03a6003c776884d014241d473580471d6e07ac132860d03e21eac3bb80e11e82042471a80a703d202fa070c49508ce11d45bb403f81c2010c09c803d007e110c04e907500ce05f209cc139007a00fc2218353001e3bb40708043020241d471a88071d1e0f1c0fa8b0a81c337f409c80e11e8200f401f844308ea119c5d384091e5201b4327887122023a3c2a78e6b033e288a09cc2c7007e03847a0803d08860a2471a8139048a0d4c0078eed1aa6046402190751d1e28940fa81cf106e39ac76982270c6e3adc83782f306362c1a163c03f01c23d0401e8443051238d409c89a8851300f401f844300ce0a24021810101390a260338dfd01c23d0401e803f0886003c776910105123adc0f5826516ea2de424d8b7a851337f473581e9007e0d4c01e8d53044e053c7698e8f069a0c8c54a40f9808e0272070c289007f3d5c0708f29081a00fa070c0e11da601ac7ab803d01f23d0421f8fac807f0384769806b1eae3d8401e80f91e82171c12282c7021200fa163ce351eae3d8407c8f410c02003c7768245078e1a743238f5b10a60a44278403f807a10fc300800d097a39ac22d803f09da0fa2070cf571ec203e47a083db01c2014403680671e5238d420687b3058d0f6e07c8f41001e3bb40848e35078e1282070cf571ec200f407c8f41087e18040078eed001a39ac0708f29081a01943b882c78d3a3d6a070c03d01f23d0421f82450692038443b40f9807a003c7768245083e422c430884f1bfa0b1c21c8f29023e3b4c42d8e3500ce040405780f8823f107c4308dfd0086422c4278ff7007a01ac08f83f500c6017c7478e350392040404c42c7801e3bb43818f5d048a107c4308dfd0086422c42987cb058e3adc30c823704c20f1c165436180ce04040e4809a858f091401e87031eba107c84588511f863d843008feb008208ac73582ef039e2192122c03d048a3d5c30e86211eb60b1c7944245851209147a042898d5e3d82122c03d0886)) (q (ReplayFast.packedGroup 6 0x20c3b38fc301ca0bbc329469f801e36fc01a82951c6a014c04187671f220fa47e180e5009a012475b8dfd017a3fca33dc0e50c1a0abc75b465384560c4c75b42958002003c6df84271eae10841f942938c0600cc31180530ece1d947e180fd0f2608ac3d1883f22260b841ca8293052a176e3f287bf04d91376177849d83a2058223dc031084a4232194c28b05850396735800f1b7e039478681b5006e3b4c0188e3500a60ca42ea807f0eca03f486e869f1dd90ca61948f411cd6000435086991dda12747ab43299cd6003c6df80e51e1a06d401b8ed3006238d4029800100fe1d9483b80fd10ae0ca4776869b1eae188c2168646865300dc7698e350002210412f40e5801e36fc7358031006e3b4c0f78f5701ca3d4c217847b024b1d9c7c882de81cb149c0f78f57006e3b4c311800f1b7e0d4c018821d1c6a014c00086791aaa137404187670eca3e4407e9133107e444c149829501ca3ca42ed8f41024a0ca430083eb07d21354265845d0e1a21cc329867b0e99049671a81ef1eae003c6df803100a600dc76984dd01061d9407e883f043a0d4c311852722260a540728f29000218ec7478077024714447d140e58062014c04187651fee1d9c80483f7091603943a88121024a048c19787dd0a01176e000800f1b7e18ec218833707fa3a3c2758121033a41c226ec00f1b7e00c40298001080e10b420d8f411e5218ec19b83fd1d1e13ac090819d00fe1d948999070893b00dc769800f1b7e00c471a8053000221043dd907700fe020c0ce81b7085a106c7478f531e823ca431d833687e71a647a041ef83de000219fc69b1dd90cd602687ce8663046c06c430f801e36fc01a84c709ba12741f543038092059217ecf91001e36fc01782450d5608d413080bf0c020fac0a2813b12061d42122c5fb0c320912176c04d061e413a157c04d0c320c4c11c42ab8c0607c201bce350d3e3bb4000803704bf07bc7ab4037801e36fc000863d00a600dc176824f050a097c75b80330c061fe47948fb7080e020c3b387691f861f2c115835b0591097e000800f1b7e097c025804d1bfa39ac21381b5010e1d9c7b08f910d3a20847a0425f800218f412782af050a44241a9800f1b7e0aac1bc834b0372003c6df825f1e523e8c2888fd285db003c6df8053000201e403a8f291d1e106c31081a9010e1d947fb83f509023d0434e8f608557000431e800f1b7e354c14282af05560e2c17681a91d1e01d419f910885db003c6df80010c7a097c79480790f1a3edc172840704662034043425f88361884043876920ee1f2c42b82c50c8e09842fd8236806f003c6df80010c7a014c6a98f0d006e09343c69109055e0aac794801d00221fe475b83f307160bf417685e3047100de786800f1b7e000431e80531aa60c8419c833506623a3c12f82850556091c1c58037005a0c0c75b804b009a37f473580a7084e180409080830ece41dc3a888570bb6191a181c02d001e36fc30187f91e523e8c7db84eb080e020c3b387650ed23f0c89987cb03e208ac1648dfd05de0f1402483731cd6066489340379e1a003c6df805307e63ca47db8407006e3adc019860301061d9c3b287691f861f2c11582c905de0f141b98199024f07d40934037801e36fc01b83031bfa08cc077880d84c21e1a402c7cb05890fce0078dbf00a61fe475b803707e637f23fcc62108361fe212fc331066a000431e800f1b7e014c127801b002201e4794841b0c42097c75b87f9806609be301850684bf354c12f83f31bfa00dc13743f38c42003c6df841b0d0203ba12fc233046e0c0c2f0825f071505d61fa83f301d6176c0ba47ad8d363d5a34fc69f00011586310864689b7180c30e883d03e103be0178053010500063fc87ad1d1e136c1398dfd1eb600047ab861d001e36fc077805700b23b4c0438f290ac221847a045618c86003c6df83370ac103be26d800f1b7e09cc07747ad89b6003c6df82731bfa00bc02a87ad0ff341dc42b84db1eb6000432b8f568f5b068c04246b9805e1874283d0b50105136e0078dbf0002109c7ab44898a16141c2bf427380023d5c0078dbf084e09ca144c45b07d109ce144800f1b7e09cc71a805301063d6c0008f57058f1874340427384e63ca403982c7204d121600781af1b7d0b1e000810502061ae2137c26f071509ce0078dbf006a3d6c0078dbf00b200047ab861d058e0fd4244848507ee09cc05a8d511aaa136c73581af010a1d9c7c887f489b73d6c0008f570c3a003c6df8059058e0fdc27583f5091212141398f41016a35446aa84db0f5a3d4c26e87f50ffa1d6404281991ffe15723fac60102f91eb60078dbf00b23d6c0008f570c3a06ec0428681a0ee215c84544db9eb6003c6df805900023d5c30e82c707ea122424283f704e6136a33fc7011ea5136e0008f571eba17fc05a8d511aaa136c4288f9102f9136e0008f571eba17fc26d8f5a858f003c6df805910121d640418289801e00d46df4273801e36fc02c8f5b00023d5c300803d8c3a11fc74a4001801e36fc0008f29081e00f2077c083005e37f201ecf5b00023ca4313800f1b7e016407787ad1dda35446aa80352012020c242848908fe1d9c3b287691e823e447e180fd1fee1f2c11383f71da600f475b860d03e205f61f583e90b1612fc236874b0c5500f631b8613007a3a3c4358288807b) (ReplayFast.packedGroup 6 0xed42d5817b0dd207fc19787db0f3d19ce2cd867293b31a2c1e182b5136b01c415c4977906225945cd49698ef6208a4b2c203153119ce3a1867292071554441c4bb207921ee2d680e703fd21ce30b823890e3153c7ef83bd0b621ccc31c8fc090cf0bec39688850e3121961d182d907ad218e260851c908f12ec2e8483d8b5e153c2e648398d9a1b3c5fb483787461f3a41ac06701fd20c61d182d9214519ce33987288eeb22243ba85bc905316343c24819840225da40bcacf102e08341018a08902f294c1008b468c7f18fc1fe481187460b5c3e7480d85c20e643678785027e3e1417d47eb91021e123eec31d070a09ea3e7c3bd0e820f5a3e2c58d0d9a1c6217bc6cd05ed1ee617087e48cff16bc33f47ad872a162c05e8799828a07ca34fc5550b2e173233fc5470b99093631b824c8cf718fc07146539c5607d474345ff8cc61e3c05e84f9910e1d2c236436387720d8c3cc448f8ebe123a267c0771f7113361dc836707a9121624284cd00ca018c6b944cd890a360c0308d76890b015402b80591cdd0fce042900507ed0dd630681f086db25944ad80e712ad0c3e3098047046d0c2621d8870860b014c03f42fd836a069c3d4808685db01bc7b142998c5e090214ad01503e1097e03790e3032d096605780fe8017180c01987670eca3f0c07e8793045620fc1ca82550015091601990150555039615880fe801f41943dd400b8c46015c41f911305c20ecc14c87c506e9000614a800f1b7e000407281831da6015c0058eb70066020c83b885704be08ee31186030c8d08ce317803300ae402404187670eca3e447e180fd1fee0fa41f58ff3045640c412083f708a612fc266839505c20ecc12a85a9060108662d8873283df01cc128400b8002003c6df81ef0016101c1288f29083610541f98f56801707bc0078dbf000203940c18ed300ae002c794863b04a23e8c10c8e6b055e3d741198f57047615442a4800f1b7e1444747862300ae4064786830902c108ee10c8e6b055e3d740078dbf000203940c18ed300ae002c79481ef04a208cc33f8f56846701340078dbf086e1f3c7a98f0d006a06fc88384ce843307bc0058f29000218ec7d1825f001e36fc018800101ca060c76980570c4618040928f530a223a3c0ce90b6824b00c40928fca827304744d3400b8002097c0078dbf000203940c18ed300ae04e410c800b1cd60abc1848f5d0bfe00d404287670e023e447a983eb03a21b4450d400b843204e400080e503063b4c317800f1b7e015c01880850ece1d9483b8ff710ae0f2c1fb800b061643947ae400b8b52003c6df80311f22091400080e503063b4c02b80df0cf235446aa8239009637f430083eb10420bf425f800b061d086609c800101ca060c769862f03de003c6df80571e1a08641198e6b006202143dc8765050a03f47fb903107ee0c842758fb101fe0392119c2af1fc904e60078dbf027206e47864139801e36fc09c8309035e39aa09cc19902723a3c11984851cd508ce0f7821f01ca013409682ed047208cc2f2802b04b202bc13f823b06e507be0078dbf01ca01bc74781a301ca01bc0398f29001e36fc0f78f570836086400081831da60c147a0836d060a003c6df80e500e63ca40f78f570836004400081831da6015c11c85fb0c3211247ae8035171602143b386d1108d0db60078dbf083618bc02b8309061639ac7ae80310bfe021483b885701c10c160078dbf01ca01cc79481ef1eae106c00081831da618bc0378e8f00ae037c33c8d511aaa125418287bb2062021c3b387651fee0f2c1fb833f89f213dc0bb830f9f22015c10e80350c021d441f583e908aa162c248875f0c550c160078dbf20ee416a10cc00101ca060c769862f1d1e003c6df805720323c320c1c0710fd503960078dbf006a039401b8ed31c6a014c0008d511aaa0a5404187671f223f0c0c18219033207440e18f531d1e133c0fa8f5d0cf60fac1f482af1d6e3fcc1828f570d321a6c34b8f41023617442dd89ae860b1da436182930a7202f410a421983060a540078dbf1c6a014c01a80830eca03f401b8ed3043243748898eed06420c147ab8601061e08ec1b6430f83060a540078dbf1c6a014c01a80830ece3f0c07282ef0612278a182c0371da6003c6df8e3500a60a5401a80830eca03f410c91130642060c3b38fc301ca0cd475b836f0c1a0bbc115421983060a540078dbf1c6a014c01a80830ece3f0c07280371da617543118f57066a3adc11582ef06de003c6df8035052a38d40298083006e3b4c3118f570eca03f40008321047a0a2c19f4183852a003c6df8e3500a600d4041876501fa00dc769800103060c84889823d0c460a2c3d6418383061f7407281831e1a06640e28f53060a0a540078dbf1c6a014c01a80830ed21b0c3b38f91099e3d7433d83eb01ca04b418786530d3e14e41ab8218860b039414a800f1b7e38d402981c51ea6066478680371da6000418287070f5b1eb477641839e1a0a540078dbf1c6a014c01a80830eca44cc07e80371da63a3c3cb8323203243fc794861b1eae060c78680371da63a3c191800f1b7e06a44ec8e34830706640fa81db030610dc27583fc8d3f039434f81648fbb03940968295001e36fc71a8053006a020c3b28ff7006e3b4c0c6819100ee13ac794862f07ed194e33d8295001e36fc71a8053006a))) (q (q (ReplayFast.packedGroup 6 0x14440da81bf195d2096328882518d12eae3288c71104b09a42358824974f015402c8cb51a42331c0da88691a252dd602c840717362d5c5ba8d209737101c5ba8c7296af09a45ab4b758c860c7a5b8ca3f18d633745abc2c50f9221748944aa983ca06640da819d199a32e419c818c84a7094c5ab837d071209fc5548a3f03ce2dc414880ff19112d5e5ab837d071209fc1298b7515512d5e1be838904fe094c5548a3f16ad2e5e02b8226972b01540ce912696af0df41c4827f03ce2d5c5b84a6383ce298a5bac2290f56217c8944b0d85220b12554ca3f18fa15f42b88a4d88f228462358b76924f03fc7e3425381ae0df41c4827f0afa15c4026847904a631f465a846b04d219f60f48aaa84a715c42be847901ae0134023802d06fa0e2413f86510cfa30fc633860504a631b4127861b0c6e284463c467d83ce09a42358bbf0cfa03fc5aa467d8aee0e0c7d7824e84a7079c146862900ae09043da87b70f763e44129907708f619f463b80ff18ca1234182848318e6067463a834918d1035e1be838904fe24ac06b48eb80b2232e340808281af035c1be838904fe07941c181e7161a2dd451f8929124e0ad4110802b149a2b8446588eb113212ec102892e949b31ec5268cda924f28fc0f281e7124e2e545548d4d19b60a346778221149a00aa554c92703ce03fc0f281e716aa0884554802a972b249c0f38c7d16af0a4407f8c64947f2d5c51f8c7a96eb15f42b8847896af09941348cda96ab2d54148828b19e12d562be85770ae215ec645828d1f8d2d460f380fe961b0df41c4827f0afa15c46818b5118dd035e1be838904fe15f42b880d71a0631bc5868b5188f2332c135846b12512c361be838904fe24ae0f281e71619035e06b837d071209fc0f281e71256099c1348b0d18d52cee20784bd83ce03fc14284bc961b08dc10f85e5005524ae1be838904fe2b12494c1e503ce24a4495802a95c311942358c74958b07940f38ab391f623f40154aa9925a24ac47580e708d63192512c1091f11035e0f281e701ae00ac1be838904fe087c66d8c7b04ca23ea06bc37d071209fc06b8cef18f6079c1ee8d1f007618bc0328a2519b609943068ff30f4e03f486e8a838482434c64c4a63821203d206bc1e503ce088401585e501ae31ec526823719b5293613288fc81af15c42be847907ba29341338607125611ac639804114c631e4310840d01ad298e2b8857d08f2099c4958a5b88d6119452bc69918e929362f28a4d04d211ac4954a4d846e31aa493c1e503ce249c492802a947f099c6354a2d83ce079430e8221142200ac512c5e5046d2846023804d187e319c21388490c8e135442b8c7f20ee186404381b513b631c2504c4b91f11276e185823487c30f841ee851c8cb31854270457f8cb215fa4ebc22304420aca4e5c25b05710f7e1ef8470937717ac2ef86e29187113c22386351f4522b66d5840f1e211e3e456820b118513e62c884f911e10aee1c782c113750ade15d8381056d16162c287750f1d26ee12a826c931b12fc2ee49658e7a1a2c3cf48398e7a173240cc6f310311f3e05582b48f3f0f0c39a47278b3616c482543d58b36219a17bc3d505ee2e6a1eac96516190f362d7854f0b950bde58682f7131a0f541d087490f3e0d9c1e689a506a612ec2e8854f03a6046c06f87268f3f2c344c68a09100d0f5617b8b0d131a0f543b0c3bd0e8222ea1eacb0d131a0f5416e87ce8e4f2e2c5ca8bad05c21e7a266c59b0ec10f5617b8b0d131a1d242668567077a428c7ef85b10e4e0f544dd86a10b9e276c4eb80fb0ba2165c41c80e70a9e072c37089cb1c0526ee16e82d31375282616e89a493e30d9c89e498d975e081454c48f3874a0ef452b48718da60bea393c741074a166c3938a0910e223561d28747099922ee1d0836907a922e605e826c8cdf19bc442481983160d2a3f2c5b10b991f562d98fdc8777185c11b42d187760b423bdc39b0f5a1b4c3bd888b11e11d863a38728861b0c3436f42f7961a0bdc479881909760b743f28201145a22e445d839b0f121dbc8518b2d14c6296c1d085810b2e198c3ea883914ba1c743b087ac8fcb1d2440c84bb0ba20b740f18aa911ae23543c48fdf0ede428c5968ae30d162b6c1c683a10b02165c3888ab30cc61f5441c855f076e095438e813110fe1ee43f249778e8228424b0c0e70f3d23ce47989f1040a2982479c20104122b8240cc81912c11f96526820115891f5651f820115711f4616e90a283e723c43b081f28edf12bc2cc8b2c8cff165c33f45a18ce216822b3c3bb05a60f5a26bc2fb0fa21f543f2876f0ace135a168c2d11efd23c633185910e39205e2c8878e8e1312fc29685008ce716bc2e742f7944a0f1417b88168cdf207c26b43ab848e410a17bc97707560bdc5ab43ab944a25dc1d5867316aa084454142f792ee26344bb8a2511e623c416d8a8304222d5425d88670b2e2d4436682f7110a1d74441873d0a4e153c5a98b750e1a1c241e383570c8a3bcc59d86bf0cd71bb4378866f0cd617e25bac6e70dd2414459d4b4781220472433c4bb16590336367886681930334064802a91131d7c24845098a122222411cf750e311d8e3b18822959f0b843edc6d30fb51c6e1e48f690e35294e0fa8490944b20c45cd4a098b62279e39d85cc93c70eac339486785c21f6e1cc88668f3f) (ReplayFast.packedGroup 6 0x1c0c653901f19f1035e2b0823500123404637838906fa087c110827919ca26dc203840d19f60cdc16f831f197a3414646806101ad26de48688fb118e02f444a84ad122125be21f82f6904b1b743b9c71f1a151d3e0f281e70bea41022b0c0091a0207940f385610056088467286230bd333f4637841f10c1158667e80091a0231bc2be857108e6119c46c88f510421fdc3628467083e143610284a688f3001c1e8c57707061a8c3478734846b07940f3912083db17a433b414d997a414c67241378d4a001a004c009000d035e31480a7052e09043db906701da12347db8cfa80131a8c6854007801231bc68180d706fa0e2413f857d0ae218142358479029a09ac6658047009a312c653800719fe10940db8bab08f5001e0268ca7008e312c01685710af607b409b83e90fee1ff43bb8759046a186468384e709aa2fe4573813f000d04de2038427081e04dc68041ed808e312c11881ed084e103c680840119f507b60268ca7008e312c01683e90fee1ff43bb875903da001e04080070a1907b60268ca7008e06bc625414d8ae215f423c800918de340c1be838904fe284209bc7b119f5002606b802d06fa0e2413f857d0ae207b463d84790012316c0238045147e336c659814d026e024c1168d2d088210fc6a18d3d09a20f42116c467136d04de68f813719322894696846708122f5209bcd1f008e336c306821b008a32cc01680a700be07a44b780bf01221dcc3a789ed09be1ebc09b822c829b07b41be838904fe035c0048c5b008e28fc2b8857d08f231ec0a68251012610d44db84671a590f6e0f381ef012603da0a6c1ed01ae002462d804719b628fc63d8d4d06ea05343d587cb07b6350c20f8d2d161a289464c43db83da035c0048c5b008e336c63d8d4d0ed6053626d8d4308760bda004c1ed06fa0e2413f80d718f600b42b08cdb009a32cc0048d43084e05341ed8d1f1312353432b8825109e190c07e8b9719dd26265a882b116ae33ba412c61d10c2212469684d1063e10c469e43db884e079c02c8621010641dc07f84bd10ae33bc32b82b11a9905360f6837d071209fc06b802d18f6158466d804d0012350c21386011966326402980ef024a1d9c3b290771a7a3e4407e8857104221046968cef029a191a16fc43104a1053630f86211aa6347c28784310fbd00260048407081e1ec468f40098ac2336c3098cb305be1d9c3b287691f223f2407e87cb218a353c004814d1a3e0f6c6778637049e276c14290f31a210f6e0f3862f0f422a0a0a6c6130c6a0f6c65985710af634f42718ead09a2119c696843317ae02f456e40098c26002402c805700aa347c6778cc50c6a0d0c32782351a2234f417781b502990b7e16f8305010634f466280590c9e347a2b0c3750f5e41dc4128d430ac2347c02c840f010520961ba87af20ee109c077808309b6326402b8d4d16a20ac4677456186ea1ebc7e290770ed603bc37b8c99088a34b2182c055033a01fa16fc1b7010e0c1420c842b085e326468f8d2d088a350a129c0a7018507b61be838904fe035c12981ed05bd141e34c8c5885bf0b7c2b8857d14590b7e016857d0ae230fc023804508f228fc6358c6705be31e431885070d322b842b0844320dd158663385710af631dc27184d117b1141e6338c6b06fa15c41c3857b18fe0c74273882485bf18143c987af1f863f144288eb105be31d463b843f04a231cc206856083db094c06b802d1312141c639863b167631e42fe8b75147e31ac52b8a5b0f5e3edc83b84070862021c63b853d03d92dd631d802d009a319c5ba84270c763edc2188c7705be06dc5d5c7fd16ef1d640434b75884e17f463a8eb10ffa3e443ac8851010e191c0db861f1f4631dc2878c809677094c4c486971905295e4c4807d01ae00b41be838904fe28fc635860714b61eac3d787cb20ee0b2c162828516a2319408b8305041a25ba283c98904a6035c016850718f218c459d841514ad2cee016850718f2016404187671f223f0c59d8c6b0c0e296a59dc02d009a319c30283e908f643145708c7716ea31fa52dca3f1fe631aa526c05903ce03fc1588c6d0c5e12f24c4c25301ae00b41be838904fe293452d8b7700b226242838c9716a20ac4676862f1675141e02c85fd083618842834989881e26225cdd0b501dd2dde5bb82691a3a15f42b8847908d6109c4db84b917a92dde2be85710c763edc23c826908d612e44db4a5b95c215f42b8847704d201f41be838904fe296a5abc0570c4612f252dc11d136d2936134825306fa0e2413f857d0ae211e452d8b7681cb079c072498988d63b42412c4d505f22f1a129c38904a60a1406b837d04fe20940168a4d16ae30fc0238a3f131231aa5b8cfc30f9129362be857118fa28b61348a4c904b094c14280d7005a209451f8b711313181c7f98805900a1eaa412c3890706094c15a82b901ae0df413f857d0ae211e40268285005a20944c48a2d16ae2e6a5d3c33920c52e6e2078b9a945b020c3b387691f221f2c162826918ce181423d90c507d231dc63f8ae1145a31e431b8b75887a41ba4c4cc7d04d22842412c00716ea2e9c04387670ed23e4435587cb104a262463e482580aa016441282c504d2319c639860508f6190c1f48c77066e2b825d3c05500b207940cc8ba7104a063c0c68bab067232ac0da8d0c9757015441288691756)) (q (ReplayFast.packedGroup 6 0x212c120474f8d26001a381c407081e094468e468181fa1e8464b464580b2401c1e7461b8e56352a06bc0d718c10c762068c50807300e418e84db884e107c62a431d8072001c21384d4850f02f44d9423b87120e0c0f380ff1f6a0c7a0e1c6571a7d059e0298055192a0cdc643404f850a2d4201cc009050e00e400381c3009e059c322857d0ae211cc224802f10b2345c31088ea82cf0a1c00380090072070c02786450afa07942b8857b03ce0f740b38d290476335c10f802b08e6113c026882108ce138c65787fd15b630940a08b768477091426d805700a634fc67580e51929059e003800900720a1c0e1804f02ce08ec18e8cdd000a17ee30e8860863b070c0038009050e00e4027823b063917a62f88676863b0f74017831d10a2215c7c890770bd22084043830503320534660431d8cae422c30d861f063a356a11dc16707ba00bc32a86910c7608ec3b390771f22215c671821f0c2e17a42fc88212116431430f8d330d8e34da2f4c1e503ce087c015804d104232b211dc02f010e03bc041819900ae01540a68cbb01ca321a0b3c265055609143d587af00a601543e59077058a021c1428199029a2d44643404f98ee17a41ee85fb18d6180c01986810ece41dc7c88fc310ae08ac11d8c6d04420bbc63580330c060df42b883eb0cae422c26386d118fa186c30f8c7f0caa1a4402781670dc11a0604380830332015434045fb8bd20f740f281e7043e185c015802d009a319c2fd8087060a0664340c14d18d117ee3b390771f22215c8628657211631fc63e861f0c4619546408c6d0d8e40722f4cc7309cf188402c90ba83870a1c27380070d521a4c004857d0aee15c42bd81c30bd217ec43784db1a4117ee2b08ce28bd331ac639856180b21fe20e1c0070d26070c63e8c73006a195c02c90a88387158469086210385158630e81c3805e1804845885110ae3e4483b83eb010e020c263819900b2070c0d78caa89cf001c3498009050e00e40f281e707ba137463b8d3f0c3a136c66b821f005601348458caf10ae41dc0d7808689bb10c417b4287800e0a1c26ac6a918c50a1e1438c5d187e315441084670fee1b14251848318820fce08e8f8887c3029c2468f86850f0a1c003431d8a1e3e8a189c50f1f1d0c3662e82878d22318a027cc8119c2091426d805700a6356c67a80e5193900e629380070e0e1c0437d80390ae215ec6268c5f18c6318430a82870d8e1c7c18684e28073001c88680350df61c04300876720ee3e4442b83eb0cae131c18986810c42188c01c83dd0d2235840278d5e8627356c6ae82871ab10bd664f872b19390b7e02c83f683870794026815e83430c4c0b240d78e56318a027c6150d8e0a1c6ae8cf70caa407201ccd251a4e0a1c69140098012340402780390e0e33e2031c8ab115e080c45b4039809e00246808c6f03ca079c03180d70846068468481c3197a0b7c01c81cd194e07a4463802b07ba237c2798cfa80730024680804f01ae108c17b8c6f00c6068468481c3197a149c0f281e71896015417a803900550bd61ee844a85bf31bc0048d0100c6013c06b8423034234240e18cbd0a4e07942bb857b03ce0f8428e802b0442339403080091a020884672862305ee00e421a85e880730024680822119ca188c10f8ccb18de00e462584bd022622520e1c19903ca071c19e8c4b032e00bc275851919f6188402c83f283431bec68040d780c6013c0048d0101ae339420282de81af035c65e81c70386312c653842f00ae0492031c04f001234040f28063031a0cf416f4063809e32f4031852703ca15c42bd81e705ea329c27184d10342230445f802a85eb07942b8857b02be206c0ae4063997a013c0048d0100c6339406bc4230c461804323885110ae3e4483b80d7189606ac04342df8df63422031c06319f6190c29385770af6101428f8fa280c700b465e8d010c42105c4358063100220247c8875901ae312c0d5808081af01140c98ca6809f002468080d719fe31bc02782df084e312a16fc045194e103420f8cfb03d20b7c64682f5012225b217ac14d197a066c0fa89e885bf289467e414d83ca14440c7404f8012340406b8601005a33fc637857d0ae2013c023804512de332c6538cfd08e6208423387fd053e08ac7f58cf903a6288c09f8a9a809f002468080d70c0205340168cff000e312c16f808305ea33e43b38fc31f2200b418e8d09093a013c0268ca7218a341c363830b0dc5013e0168ccb009e1374115449d9f2200b4875431da0ee215c81d42f58ece3e44016860107d6131c17a86fd1a110bd63818d07050e342a16fc1e500b2015c02a8cfb19ca32f42888197068a0ce468486fd19f1053606b802d002e006467f80091a0231bc00381e70bf6177c30b86151996341c16f8c4b009e109c18e84c71f4e0fac3fe8759053e0bd467c808300ae01540a6431d9a02312c2138ccb063a1ebc11582f505de127467c431da0ee3f1437b8cfd0106016402a8cfb066e32f216fcd0719960df42b883870af6011465384e7063a135417c8b8c81af33fc0f281e701ae00ac2f281e703ca33fc06b802b07ba33ec2b080091a0210344b78c4b00b21804637803b05be131c1f587fd0eb2020a16fccff0ac20024680800703ce079406b802b0e9e31bc4128d0707ba33ec67f840d12de312c02c803b03ca020c3b38f91218a) (ReplayFast.packedGroup 6 0x1dac45983db03de1b0401548b38afa15dc2b8857b18e60994437476b958a01141ed8cab024631ca1e5c3e7026e0024003876b07962d54347886111620aac3d78fc5104122c664b828b19d92186664828b19110f2e3b5838307120acc1be83e704f20f2c49288cd017a3fd449943cb826e0e0c1c482b3015a00e42be81e50ae2079c2398181079600aa3b5c38307120acc0568137007200246398c6d18ca0a2c1ee81e503ce0f2c47f802a879715f42b88473133a024c5c18b7f092e2e02056c13700120e241c183cb056602b46368c650902094e1458b82815b0e241e5857d04a60df41f38279026e00e40048571081211cc233876b015a09945ea8093045902b666480ad191218bc24080a7051644ea3b5c1e503ce00ac494894904ca120464443cb84a60df41c483e704f204dc01c8009000e15f42b883cb08e610243b582f7104b024c4b689a7102b02f44cd476b83ca079c01582f71f121b0604b86ab9162231c10088e68c130e241c188c0879731b4317806503ce10247ca8c7d0d1e31e4845884f01fa434c120425386fa0f9c09b8009000e15dc1c1857104a631b4635840900ca18bc0208f9518fa1a3c3488c79211621444278f911f8603f47fb8fef0f2609041e582c109320f5c2e7894084a718242be857108e604dc01c81e701ee119c20482528c130e24003857d0ae211cc09b8009070618221f3c13700720024003857d071207941c1857103ce087c0238473005606041f38609856618243558b550d1e1b046768c8b0826120402f88148d8318bc145840910c2325a355c467126918266368c6507e71204145893687cf04dc0f381e50afa15c4239821f0072011c015818108123e2417b82b1812e0a5646488e9040222ca129c8d911ea251c04b8201117906061ee803906fa0e0c639846711b223d40f48201040632ac45e893b039a0f4a09bc039000e07941c181e7026e087c30b8047005608e446488e90402080c4598f7f121504de63a803900120e240f2837d03ce09e4002826515660114656812383d22a3a05bc40d05ed013e10182c2807300241c4838303ce04dc02781231a2e094c6978039056a33a407f828d022e324c24689be8073002409b8039009e02dc31b825307120e0c12783f30571048e14a80350246013c158849708ce31cc0c081bf837e31ca158c295009e0ac46398415001204dc0038039016e402431389da8563119c09142958012013c01c8137142202da129c009000e00e409b804f0d1e02da0dfc47f18f906062408a4d18c904ee2be83890aee0e0c2b8857b03ce0ad4493413988fe128a091c1370afa15c42398138816f15f40f2857103ce31e462c8d2b1a3a00bc20a805908ce048c1328cd9043e11cc2248adb128a251c05b802b009a32c409d8767010504ee7c8875102760f9a091cc7918b234ac68e846700b21054017857d03ca15c40f3812319b2087c239844915b62f544a3802b009a08bc6588bf5027e0514040901307cd048e2338059082a00bc0f3860901060a546a287670baa1aac1298c97097a03fc1588cec809f002401c8137037e34ac62c8c7903ce07941ee804f044200ac01686430842100466c804d1962048c661818106421e32091c1e703ca0f74110802b005a31e4695840119b2013465884670842190c4348d0f036a021c3b38f911d5a048c69d418180aa04840ce80810eca44cc0c0440188421b020dfc0070c1e013c09b85770af606fc4348401080a147c46187d8837f1dac0f381e507ba013c110802b026e002400387b1086e28443518c831a2a35040df80870ece20947c88d3919c6119c0268ead196d28461a480068e9f32bc0df8ca886931a8c631404f809e001c3478349189204dc004838907060ad462e828d18aa30fc2be857108e6119c5c043498012013c003834918da015c3a7803501061d9407e822713b71a3c63e49b78106405c113474f869204dc2108c748693013c3b583488a2f015c28b82268693002409b804f000e1a3c01783dd03ca079c1a4821f005601343a7805701061d9c3b28f9101fa089c6978cb508ce3ab48738d3e8e9f0d240f381e507ba087c015804d005e18d46748ca508ce1d3c3b38f911d5a425c675474f810e0c140db8cbb0c9e33aa1a4c02f069233a466486c186ea3e3437b4349805e015c04187670eca3f0c07e822706ea3372027c1370072002463c8c591a5633b402b802f08ce108404187670eca3e4407e83e90baa1e84120804f192d04de01c80090e9e04dc63c8d4518b200bc4db834913b633b402b82270f6a1eec7e190770106101c11d8c970d8208d4026837519b1276e1ee81e503ce0884321802b009a33641ba87af20ee1b0464b823b080e10c404381bb1a751b0636080ee8693002401c813718b226dc3a789db047631e464b8d4519620d247d68cec8693029c029802f043a131411384250f6a34ec3a883490242330a504c1131339276e65885710af610c42718c79080e10c469d84d1036e021c3b387691f221f2c75689db017a12e44be49db9a8a00244ed8b51192e0a445c249dba25a00224dbc039026e1d3c1c483831a3a26dc15c8d1d18b2103c50482f6936f00e409b8c590e9e351463c8009081e0f845a88c9691d731b46788ce707c2322a460c2b516a122fe5e98aa7040a2c6a42cc627201120963b38fc306e9206e2568f888ff3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b42068c90845b08b424184811a41024e0f281e705ee024c04b802b06922344454821311c10d261a488b5040223b21a4c20d0f1d067e03c819e858725ec4dc80bd13b908b62be85770ae215ec6498fc708fe32420dfc4131075060610189a28273260c4b681390d2215dc2b885ce82bb260c2be83890aee0e0c2b8857b057226a44ce80e7191a324c7e38b5508fe01e46484139840a26ba09bc0e7137103de2358bbe815b33bc6628d1f1a2234b431784152031018e0048051189630fc0318c4100e202b409b8c5b04d203dc34b8c6281ef312462580f718b904de1a480ac82471a3c62e40f7851a403411340ad8012018c620807318a201c4624806f188a30fc6258c59015a0a3462e80f718aa104c3cd80d681ef00240318c4100e231246258c3f015a0a3462e869d18c502b66208c4b00e23124028807318a218bc12087b70f96048c62d8011015a0b0c07b80f31306080c4b640f7960a080c54840638012018c6288077188a312c03c8c4905160e0c06f8389056603da091c2690589018e004806300ea311406f81131fe102b613080ac81ef037c08981f5130d018e0318c5707de037c625800907120e0c62482b300f60a2c61f811312e2261c0f48201188607144ad406381be002408980f700ea018c62440f78a4e0fbc2bb857b188a14740fa84f3132902b613283bb188d018e0048c4b0c5e30fc053805121ba37443dd8481091a1d5462a8c5d00c6431c06b4063882e141a01ec8911126080c44e4039807210342118d1a807302b468e400980c600f401c800907120df407b821f04f223ec0918265144a0884636838313ae319414588fe8247231c2f7821f18d602f44888895095a3edc09b890c81ef018c01e80390afa15dc2b8857b01ee011c022812318d6328c0f48a7912da0424049809119120bdc0fa840d084632e4437814d19ad048e01c80f706fa0e24023827902720114004812304ca319a091c37d071200e407b804704f20114031803d0012048c0ae8181012a0bdc206842318e631dc128823b039231947f88c68830315c42bd80a1087e138c63b81b309a2289a0aec063007a00e4004838907060424049809118ca0bdc206842318e631dc128814d18fa0ae463482910336286209ccb03151e080450b80911335048e132812281ef07940f380f7005504de2068cce81ef179401e80390706232447480f70472225c25c809f1efe080c48540f787ba018c01e800907120df413c8ac51166103448784b9112d018e031847918f200241c4837d043e005c13c8cd904ca2b12031c03d000e1a4c03140ad881634ea031c47918f200e4004806301ee11e46a2800907120e0c15c8c97052202b207bc03d144a00e2056c4791a8a31e401e803900120e241be8a63033e093c64b8d1d046a1234023827919b209945e040639a8a0e241c18ced056a0a340f281e715222404015804503d232c201ec13701ee107c0f381e5015a088409c802b007a060c031857d0ae211cc2338119114104e609c800901ee02b401c803d0306018c023846710421fdc3fe86c5053e128c1558c890902333a09cc00901ee02b401c8221007a060c03181e503ce0f740158047008a20843fb87fd0eee0a7c1558c891d56328a07bc007015a15f42b88039044211cc01e868f03060024031838903ca0df40f3846701ee0f740158047008a09e466c8cb104ca19f207bcc9703ca079c68e84090902252c61189dd012600aa031c03d000e018c3478c7880c70024056803d0306319431e824f050a00e411081e503ce018c023802b07ba31cc24081191145018e110841f18ca07940f3806300560f746398481122d018e63580410c0201146338063080a320430f908b1092214442984d11f861f2c63b822b0592074c17783c506e5018e0228c6718d60df41c38c71062a0bcc5c58093133d00f60c08039015a088400481e503ce00f409c8c751a56018c1ee819f00560a140238005100a0aaa031c181027234ac6978039015a088463a800903ca079c68b840d07c2324c07b82f70126025c11a802b221223240f2857703d232b40af815d0dca0d8c0314139807202b4110800703ca079c09c8617008e08e411a802b22120f741b1822d08ce06fc46d83e791ee080c49e422d8afa15c423988d911ea080c49d4139801200e40568181007a15f42b8822108e6001c1c4837d04f20f9c01680450bf6190c09c822d01263eda09ccc79083e04e22fdc57d0ae211cc5bc81bf08ce08b40498bd50812107c68e43e783ca079c01589290bca17cc33b892d0d7a12643a1892e807b09842fd803d07cd17ee023892a807b00f420f8c7904ca336201ec22103ca079c01e88b307ba00ac01680450272099466c85fb19b904e66358c7918fa319c306861d1092195c268885118ee3f0c21c822b028a2a6201ec1e503ce0fbc09c8c6b18f231f40df860d122e2ea401e802b00be024c7c48c64827309942338cd919ba3d9409c43e798ea099400243cb91d2081448f418187120e0c05686370072093c15c80070ae208840f2857703ce03dc0c08093012e110c01585cb07ce0f2c031c76b041a018a3b5c3cb11de1b06102894087cf0df41c183db8d460f5a1e5c8c511c6082c4694181815a18dc003860f0c9902b61e5860907963e241e58009007204dc1f3837d071209e4056857d0ae211cc0c081e503ce) (ReplayFast.packedGroup 6 0xdc66d860d008212542b8857d08e200fc64c821b001631ec61d81df03ce02b40758c5b0842014c04180b90ece1da41308f911f861b0c06d87e107d608ac024846308ba0e5465984cb05e2050c0a2813d0ea202a408d82bf0bb609b40fb87bf042a16e42ee40eb87120df40f38043021a09ec06d40ad892a15c42be8471007e326401b8cdb001631ec05686cb04c2010c62d842100a602e63068041202a3fca01fc0b9007d030e3fc8ff2807f002c63d803f1a06040c7c4807119de00fc681800b18f6040c06182a701f5030e68f862f00ca00fc681800b18f6040c7c4806718b610546a6847f09e203ea05cc00b18f6125401f8d03020602b40f38073059e03d201fc037001631ec24a857d07120df42b881e7057e09ec05c803f00e600dc66d800b18f612541c4837d057e09ec056810118b600cc0248cb3084218340d782f7010e1d9c83b8f9110ae11ec69e84371a86262432b8d4c807f00dc66d800b18f612541c4837d057e09ec056810118b600cc01f81e503ce347c20a82f7018601640418cef0eca08840388ff7005601242248cb30c1a0bf46888281198a060c202907904e5030e0058c7b092a0e2401b837d057e09ec056810118b6105466d80330afa15c40f380650c5e12f400880b988e2036a056c57d0ae211c406c403f8ae2079c00c83df01b500de0058c7b092a15f40f2857103ce087c025803719de00fc056802b08e20f743658d1f00ca18bc05c810118b600d425e40b9801631ec0f3804b092a15c42be81e5015a11c406d82711a06087c01583dd1a3e00dc67783890706326415983f2815b002c63d804b092a15f42b881e708e2036c1388d03017202b466240b98172347c01f803719de01bc4058c98815b002c63d81e7009612542b8857d08e2036c1388d030d9602e468f8051007e00dc677816901d632640808c5b015a0bdc2248613018608e2075c3890706037c240828b00f60acc0468bea8173014401f803719de002c63d804b092a15f42b881e700da01cc62d8c9908e200d406d826104e2340c1458787010500fe01f80eb00da02e2075c00b18f6012c10f81e503ce00ac1ee80b98812347a01bc03700e201e403a8c9901723312061c035066a0c2c6598d4f033a441c86240b99a3e12046694037806e079c0f2821f001631ec025802b0afa0f7424a8d1f1932120447b88db0ae211c406d82710bca08d411c910904060d8c49e4037801631ec0f3804b092a15c42be81e508e2036c138821f00560f7468f85e5046a060c11c8d4d221211fc46d836307cd002e05a8037193202e400580ed19dd02e6061803f8842316a005c00b043e030c62d8037193212542be8571016a11dc0f281e70172119c4898a9b0056013401f40b9805e015c04187651fee03f43b3821d0afa15c405a847700e601bc68f8cc50c5e40c41fb817b02ee2c3c53c80b90ea1002e0618c5b005e00dc61d81df19b603ac6a1842d0c0605ac67780570d72020c122800a82d700dc64c80b501db01c400382a109e503ae66d80c318b600bc01b8c990842100437b8d030ffa09f43ac8cef01d3015c04140c3806e326405a81e700ce21540034037892a15f42b880b508ee07940f380a7006e316c07484830902353468f83dd0c7601b47db843b0076119c6a188210fee1ddc0618261104a00ac44f876b0d5503a601b8c5b092a15f42b880b508ee03a40368d1f08ce10244ee808d184503a601b8c5b092a15f42b880b508ee07940f384671292252c572802b008a00fe0f48cb2806f037c24a857d0ae202d423b838906fa01f40748037001209fc08b80790586347a01bc0371a9a120c24a857d0ae202d423b8467176100de01b8d1101d200bc05384210546014c3f8819f00ea347c6628481035202043b387651fee1dfc0ba4037814e03a40768f91005e15dc2bd81731a9a00dc43480790c8610147db8fa31042147c21b8d42806f120c02980df1a3e105401f82ff02fe0a144018d8120ce00dc075816b198a01d419c824a82d715dc2bd816909f605ac292894d0ea105ce02980df0aee15ec210863d05460d0c0cf8d81198a149468f8037090241e427d880916c625343ac84d902d60202076c05301be20040768d4d084218f41518343033e36046628d1f20f200da076c8010f02014c24180ed050a067c68f841502fd03a621080ef202e029c0298cef02e6353411e8cc5005e03bc3b280e90516340c152906d0d36350a152c32d00021cac6ab423d99de00bc02982a501de1d9c3b28f91094203f48898321047912862ea886c854b1054216842b1a3e350c3278d3c847b1da436287651fee08f40f284d31a3e01dc0cb8511094a34f211ec23d014e014c0b98d4d00fa037c05a84950aee15c424080e71a3e01dc31d8fa30a2234f408a85cb0b76265a11ec0a700a605cc6a6823d01da120468f80771f0218ec7db8001080e18b425080ee847b014c3a990670f761da412080ef0c5e18b42038d1f054a354a0b9c2970c52120c3fd40e9843a1dfc07e823d01d205cc26f478f8ab2153c1fe426f885a188c137476b8122025c3aac2351f6d1d0e3a18b4b040229523a1c20d04062832161c48105851b960398b508cfb004407f45fb90fa0fa22f7c2051691141e5558203163913ce0f3807101fd128e26d88ca88f32e945518203162d11ce67e847f19f50eee08e80fa8693)) (q (ReplayFast.packedGroup 6 0x12040e68621083640242408007108223ac3498ce8845f18041f4421d801201446808c79192e00bc20780830eca03f410e8cc300ea33b431787a0843b340464b8c790012103c1f08d4500a200bc04187651fee41e430d8d48842b103c2138d1c82bb1a4c0034139827205720fec4271a0107ee14b8c8c83f333b432b8cf082eb021c0778174822f07e46808c6f001201cc646807919ca014403e8427098a045c68241f980120e0c039838900f20acc03e811716aa282208bc00900e6001c3498117027107de674828b1925073668281ab8d2633f2085c04b021506861c483831b0226d4202418389061d6a0bbc5511f4505d60d18c6882e73eb462440c3818634aa0b5c18b03b1042e30b8277046d024e049812b0215052647b820311b504ae09582030416238a095c6c111a5042e47788c5042223e2081c46f0d9503d60808107001102a60f380a90011030e2048d1c8177257c4aa40a98d96020633a80d28017102c17b40078152002c696800718b610d468f84411a86188421f8d3d080e079404087f31fee21ac37d8cc51aa61c1c0348d11067a071c0c640818152002c696800718b611046a1843f1a7a020466d860d0082101c0f283eb211a131c659804502be073407a4007800e347c02c808119b6010405484070106020466d80a9001634b405d8d3d087a350c0038d1f0c42183420390b48177001c68f80590102336c02080a9080e02ec66281ab010a02a403e80070a4e112c68f808119b61834020840706fa15c43b387651f223fdc87c83eb079e21ac6a784c71aa6189c30886c71a9a1b743958728817702a40038d1f0102336c3068041080e30ec0ef82330c8a33bc1568d52800f020466d80410152101c0058d2d086234f408187950206030c659808119b6002c69680a90866350c2188d3d0c1a010410d8407187607940ef87671f223f0c1f583e904561e4c37d84c70b16132417783951aa60594181801118f6001c1318461017a02ec3a882e3021632640a4896b02d604ac0fc856882d707ec0fe8300829302a40058d2d086234f425b8f81198a07d429c8a8a8217042c7c44103818632cc1ee800b1a5a014402b805319de326401b8f890092042c00340c38102336c0058d2d015210c469e860d0082101c0db8bab211902060548407001634b40618047009a316c65980811a3e10c42198d3d1a8606dc5d581928103030c0268cb3008e316c0258c7b005a02a4203800b1a5a30ec0ef837d0ae201640818d3d087a350c3008621010243141f583e91a9e131c2c584cb08c218640b987670eca3f247fb80eb05be16a427585dd108605ac0ba812120f2354c36386e30dba0bbc11787290292171c05e85bd16f505d661d81df0186013465980a9001634b40818d3d087a350c300802d080e02041f584cb07d2162c0258c7b08c2011c62d862102e61d947fb82df00b203ac2d484ef104e13ac00881e5198a14040c781cb0dfa34420b5c0c3009a32cc0238c5b002207940b541738152030c0238c5b00b200b42038082810302a40058d2d020634f421e8d430c42030c0238c5b00b20134659802d0022101c0f287f30ffa3fdc3ac82df09d602040b5c199033a063c6624103801634b406180110096001c054804707de149c359844a8187040c15780a90186350c0058d2d087a34f4081857b0ae2138c309837d04720c2c68886ff1aa61b1c36e86af0e51040e0058d2d0152030c6a1844118b610cc68f8059006a10f469e84071a9e43e43fe87590206297c65941038152002c696843d1a7a353c19a87051a21030e0058d2d0152030c62d843f1a7a040c054800b1a5a030c62d843f1a7a0f6407a40c38c02087c0548407001634b40f281e7006a030c68f83dd086200ac69e805100ee04946628cb3035602143b38f9107d643e426381a11a9d030e31086010152101c0618b9b016a02a402c8621006a101c0058d2d1876077c64c816b0216020c80480090ece1d9483b806f00e203f47fb8857198a33bc16f8657067e41b20b5c059006a02a4203816b0eca020a0b5c05901fa3e2407d8071050a090467740c380b200d40548407001634b40f38c7b02d6326408280d51036116c03883e901f633bc3f98285018505ae0548407001630ec0ef8059006a020c80487670eca122c2438f911fee05f416f41038e02353a07ac7071a21030e07e824081530bdc0618c5b081e00d42128d1f1a7a02a403b8cc50042004401b8cef0536000431687d2818702a4033806b00da01a464c8cef1a3e18bc206840b1a8634f4662800b1a5a07d46778383070e030c63d810f07fe34441a383231611030e0058d2d03ea029c35987bd1a0502a61be83870152350c0618c7b01ea040c17b84270846316c69e8045008e430c6598cdb1a220c540f482f312e5040e07a8f8901ea02a46a181e503ce0bdc2068d1f07ba09440158c99044233bc1c483831a9a0af414b889a81eb030c00380a91a86002c696811101e9030e0548d43001634b4061810f01e9030e0548d430186010c07acc5b01db109c17b40c38152350c0768d1f04a2353430e83dd0c0207940f3823501a600dc015831f04c233bc10f8c9919b6017414b8041018503b605480b71a8503ae20783f48153002c69680a918b63eec68f80ad881e0bda054c03f0d66001a01fc10f0086027201bc1e503ce088403c802a8017) (ReplayFast.packedGroup 6 0x336203ec00f00ea33b402b802f1a0200d400381e700fa00440398051192e020c66c87670eca09dc7c880fd01b6437422d896280fb0f74007802f03ca079c03e8cd9010f087c025802a80fb00bc03a800f19da340402b803501061d9407e82271a8a18ec3b38fc31f22183402883eb04560124658908d0286051469d89eb02ee2a6203ac00f005e01d41ee80370092012c6588cd90c1a0bf403e8d0f00aa330c5d381990396021c69d87671f2211ea03ec00f005e01d41ee8037009633643068049196200d4003808301721d9c1308f911f860fa41f590c5211a08ac22d84c71a8e34ec17780d90dc21c7c26e807900fa1af403dc0e5023501d603e800703ce347403a8cd904ee012c06d846f011101d602c8051009232c43068059006a001c04182fd0ece1d946878f911f863fdc1f590c5211a08ac2638d471a760bbc30a86e30d8e352483c8cc303962e9a028c60d006a079c04180b90ece09847c8828901b5003e01a80e100ea00bc00381e701de01ec008805100e6003c237869301b6098413b80830172332c430814a801f33f40078ce880f703bc070800700f61a4c6748057024a188c0ae84bd001f324c00787a2824b06ac003407b81de1804070807507ba00bc1c48383056a01ec6728cfd1a0a015c09d8049194e049467f8431047607ec5bf413b800e11bc0f281e70056036c10f82610172332a03dc13b16aa01ec029808302971d9483b80fd10ae20fc0fc407b991601ec02b8770827701f406f8f8900f6041430e8ce900ae128a077c02f00ea0f7401b804b00921804070800702ea03bc65686570d2632d2077c07507ba00dc0178049009618040ba807901c201f407787671f223f0c0be813b01ca0574002879304c20cc209dc07907120e0c09d82b9033d04ee06f813a81df0f7401b8049009618040ba864300f2020c0438053036e03bc072813b8cae01ea077c05302ce324a03dc57d0aee15c42bd8fc700f634ba070c075005e00d407080110092012c077813b0296039430081750cae422c66e8cb50c3e0bf46ad8d13067640b4142817f0fee1ff43e58759053e0b24043822b078a06647df417f8cae43140c98d590626070a0bac01110a2215c7c88fc320ee0fac041808700aa06640ba8ca1174e05343a7417582ea2aa20a5c04b009212541ee807d000e05fc7f7845b0236036413081b50ece41dc7e188570f26195c8458ca30c3e43140a541b58106021c02981af190905fe3fe8f910eb2214404180872116014c02a81990c3e321c64e834520c505d60a1822a829733746708cdf0caa1b1c30a901c82770384300802f0096332c01a8049194e001c0d780870ece3e447e1849d218a08ac68382ef0ee61b82077c02f01c20124008803500ea03bc041808700ae01540cc8ca5197605340db8cea81df00bc070804b0092005c01a807520ee215c077813b00ae09ba09dd07710ae1d9c7c883dd000e07e465286550c7643148458cf30c3e185467a86c70bf103be0a58cc881c300d4070845b00ea0f7409d80ef010504ee22d87671f223fba077c1e503ce014401588c711ce3fbc3fb86c50a19038603a83dd006a00bc0f281e701b6098407087930f5e41dc041808700a20664355802a81c3001c0f380db04ee0f7401b8cc900ae188c4654075805e01d401a80ef01c204ec02c80830ece3e440ba817d88b608ba0bac05901061d9c7e1800703ce036c13082770f261a4c002413b800e079c68b846f0206041406d8c9104c209dc0298ccf01061ea43c940ef892a03ba070c04b009202d407087670106021c02c805700aa06646558ccf19ce32fc30082fd174e3432070cfc31f22001c30083eb098e03846558ccf218a08ac69182ef0286185404386e320ee1b1c42b91151a49038630081df00b2188404190090eca41dc7fb885707ee038438987151872086c3a6408183ce020406a4075805e079403a80350276348432b860110a2215c7c8907707d6020c04384c700a201540cc8cbf031a0ce468681b5219232aa09dc0b503be0164310900901061d9c3b290771f223fdc42b83f70cae30f4070c5a90c42180407083e908a605f203dc1051f1101d6017838907060ad403a80570c4601ec67d8d050f66323409d8035201104ee239810501f5045e02b8011005a12f203dc07500ae00bc05a81df00f630f408b8011005a012c0418cdd052604ea08bc07b187a015c05a800703be079c077846f0206036c0828277193633740198293010503be03e808988920bda03dc0571c1101d6017800719ce15840858cc8805f0024028811700ea01c403d8215011231b4017808320ee215c0fc4089801201d4038807b022e085404480350c46002402888ca811300240288d0118f233b46a2802f136d01ee3458075000e1a4c03e83ba80eb045c03a8d1d00f6001c3488d2680f731cc6488d21084e0b1c0774075822e0024028821d083601ec03a8089005e020c83b88570c42422a044c6210836077c61b8c6502ea1d9c3b28f911fee0fd41fb84870916120401a87f480f7106c0048051000e01ec0178c6f18ca31b43d9880b18fa1a4c63a407b80fa002403d8621083601442be85770ae215ec041876501fa3fdc1fb84eb02fe3234645822720623f1c190819105ea020c3b280fd0c8a022464a81cb191d05fe20d86210012014404187651fee03f4804800702fe))) (q (q (ReplayFast.packedGroup 6 0x7de1de873f1175077e37484bf0a5a05ec28041cd836a3db41a541c3830e0eaa0dbc40d1b3506d617283468133010c04c41ab870a09e20d3c3930e3106863798736833f1a347ea419583ca0b9c7b5417f8dba0c620bec38506f60e240a6417794ea05ec509417594a2302c0b78b4282e70c5c18c8167809a08da0aec8810e39045e378811682770ad409d82b8829b3df44f2838a8297012c10b413b80e2442209cc2e9071504962f185df0de9048e42f87aa822f1bb42fc410b8f820aea082c57908e1040e3b687c281eb1a1434485f881d7016407540ef87822062018c0310609039602e90dc81af01043f040c380ca0a6205cc39d11e102c61ee829a81530e94266407980f21f7a049c5b10329023e2cc84af0b91023639f8fdc810f0b5c1eb408387261f12040c3c30d161cc203dc049204a0c0a031c61704ea08da01bc1e503ce021a017c201041225fa016c65b0481003e1018c12800f001c007807b010231040418c55011a00b42418122805b003c03d838301020e2401682b3189631041298c48805b00b4007807b18ae020c62a808d00c6001c0478c51083a0f7401b810b0092311c6218779005e3132047c07b001e020c0168c5718aa10441f7844705ed023603d800f010631540408c41005a315c62c8429011a3144240805f0c4239041fa408d805a003c03d8c570106315462c84291896020462083dd011a00dc42d8c48811b315c62a8c590852312c008844f10b605ca041c081000e0e241c180830d260ae2041c0070d4a020c007807b010231040168c571896018c62c815d18ba0a4430e808d18a20f7401b80491452310a046c3ef082e12342258bea8107003c03d8081188200b462b8007189201746248c4b0d26317404186a518b1020e30084230ee10206007807b00c6001c0408011010604140814083801e01ec040807318a200b462b806f188a01c46248c4b18aa10447ca879b01ae3172040c00f00f6018c813802d001e01ec62b80630aee15c40828c550b9616ec20e82f7089e001c1be838307b611e203dc07b0102019c07a408180f600b4003838907060204046806d00d6022c15980390d1e020c5aa8a1915220804582408d880e03bc004823501ca3edc0468d1b083a345a046c40b081234a2040c07b01de00b400385770ae2020400480e50b960bdc07781e503ce025c355802b01130f2c4644081871215dc1c1857b00da0234035806901160acc28e8b7f1442020203dc00701de02a403d802d0aee15ec036806b011e019c034851d07060e24159899d12b2260c4d6816f0103022465e407b805a01ec004808100da00e44d2408999760a2c643408180f60024003868f0102020e1c1806b0712019c159806d01723392040c00900ce0e0c035838905662d544ce407b800e03bc040402d805a0224036843901de1d52016c08907ba003c00380630106101c218843718aa316430080b1006e00b4024804b1886311c0498c5f0c2a01ec06188510cae191c62e861f0caa40743638c6081873e447e18fef01c2116c13080d880f7001c0078083080e022421b8c590c020f740588037005a018c0248c430096311c0498c5f086201ec62e861d0cae212442884c71f8608ac17786e10e3e1af203dc00f0112020c0588079086201ea058c43718b2312c2038c490c46216c8458c41109e01cc07e80b10c761b947d182850a2209040308c44816301cc30440838112003c0588c590b6e003c0038089016231643528c550c9e311462583dd07120e0c1c38c410d1e317415c848305221ec414d807918c20d440418c488163003c00382f709aa136a044c00f011202c4061831d05ed030e058808901860bdc20f840d1a2d030e07780b10112001c07280090186045c67d840d12dd045e034806b016e339c6398cbf0c46045a061c06706920bda058c0b1001e001c6808c591a3a03bc06180e5001231e4035806700d233b464b8cc30c5e045e05381f50f79030e058808901860bda077c01100860022049d0c505f21d5a044c4070162003c00380ef0112312c6288c591892019404986931c123172049c0ef001e02246248c511896101c0038c551f2a0c32044c0ef087e02240038009011a019c09c4089880e001c1c481e50706079c0218081020202341598089022e024c48a89170055045e0fb8cfc81270df42bb83830ae208b434883d70b9e024a077c00703ca079c11080ef00d600240218081056200aa077c4070162003c003806318a231643108449097211bc04080d90096422c1308c4710a23f0c07040e5821e040a070c0410c1a3fca05cccfb1a0a019c646848d052e2e0a058c3d1000d02260f281e711fe24040154083865a2f92007c00707a2003a03ec47f10b101d6108820b13d1015e10289ee80a718340d3405180a225740a0897280a305140a18954805f15ec00880070aee0a0434781a10a3e3e82007c00f084e003c017800703fa0e241c18035081e108468e8d2b07ba014401b810319da041415988b10d262a445828d450402145a028c4251a761084695840f1a3a00d420383890706004402487031962351411d8c970572014c028807f0a2e1d9467691330c861f7c058833709d60c848938cc280a306640ce814d1985003e0078d01006a01d4676807d1a3a014431780570106045c340876480a3003c03a8ced00ae00bc00380510216) (ReplayFast.packedGroup 6 0x640108407013a02fc20d8109007e013c2f285ed07ba00e4052805d013e10347658df30c5e38ac05388c90f7a07a432981c11cc102fe00c804f004217942f683dd0072029402e831d080e027c04e8f1b1d7e107c3118f0f119200fc0848de71c3607a40538e530f7a070421f405d80320084203831d013a0f74200805d1db23c6c088841f1e1d013e20385ed0bca0f7402780bf0c9a3c6a05fc3dd009e3a7c020801900420c74203809f033202742f6841f1e1e00fc08881091bce3b6470d82650556029c3d387ab01fa1ddc42080bf1d7e07a4884824f1ca60c8414281c1024e39e2027c0190042101c18e809d009e100402ec41b02221034772404f880e17b42f2864d0032008418e8407013a106c01f8109081a17b40108eb31be638ac02080a704ca0dd402e87ab1d961ddc3e5824f017e0a1402788e888f309946fa441b881210347994401880e17b42f2864c863b0f7418e847906c61abc2004363884a0d8a18ec479090e1abc244831c8247181402082670246106a244c3dd08f7102c244447988f211ea1f4c04107d10c761ee831c87570eac4a9852b12a112262118d9e890f0f74200447b87ba11ec6ce84091b5111ee21083dd081e3c3a152c2dd05490f7e2cc83de88f310941ee8478836f109c0db4479883a102c6cd4477812e111a239c3a107ad11c62d88f7281cb03942ec8666847f0c94146823e88df050c09f8a9e88c72e34549814114351186101820d13fd11763058265100a07c2220c607083510fe73c81f51c3510f62cb85ca87d7084c23c436b80820faa074c6230c8e3a9c074405780ae1f9c1b5820704022b5a1b5cb4d041a2a2a07cc511099d036623286050bf6129a02ec62f01ca212c070402d895e12ec34e869901b237e41b584bb095e036434e8d63097612bc06c86930d3a12d414e80f900ba37fc06c843d0bfa37b46ed8065217a00b220dc2671fe5017607c84b5053a12ec25780d908361a4c34e805d053a10f202ec4bb095e036402e8dd910b6372202ec5fd0882375c6e3805d087d11066e585fd00be376c21fc28b005903e625a829d097612bc06c841b0d261a7407c843d1bda375431080d90c06191c4288fc301c2099c6ff443d881a37b2218c2671ba503e603580f885972dc4165441b8d421a746ef436b897612bc06c86990d3a0dac20d84e7095e12ec34e869901b237e220dc41b1bf10dae25d84af01b21a6434e84b5086237b431d825107fa006c1b5842718f210f42128df2887b170c2444431897612d44d2402d8c4600b21f4c60d07d10b3e16789ae880310042188da687ef0fdc78c841d1e4110ce775840b1dc110c62128f208803102c2078db687ef0fdc2048f3687ef0fbc20883f687ff102c77f43f788163c621f9c3f118310fb62b985c887d33fec1f64241803a09020d3c875034d0f9e1d287450b410f861e1873087b718d41fe43d990521b4c33741df8b56077a0dfc05f037d0ac61da82b087130e24003865f06fa09fa1e8c06f207d0f3e1e788c5041e22ba1e7c205041222aa171c2e313fe083c53c43cb883e36ca171c205041227aa14bc2971c1638b41468e0e852f0b8c14b8eba87770e7438c43878b6a0e1a1d9c01b0022036a1d5c52f0a6e253a1c3c12b11de0844462438391ba1b34472435186c60c761a88db2862f0dfc1bb8316805f16d401742e985d20c72091c1230cc90d8e213840f1e350d462068d9c86931854291867682e705cc2f586dc868718443098316805f00bc4ab820f12d500be017820512a90cfe2f185e88673094c06d4337819e00aa0f6c5df03d90cc61c2837b04750c7636b84c286270dfc261423786360c641d382368427084c105821114f10c362c385890b062bea185c46b1e05084e1098b0a860b3c3c799841b1b510c0e18185ef15a10c0e10582111509084e1028a9680eb0e9c3ee405780ea015c03a8a07041e2a0203ac21300e9015e104805685930b2458542fd8a820bf217fc9d30d9a275217ec5310a7229ba17dc2e51d510be650e8357143d0b9e173815102650bd63098a04836b01bc03881b485870b0c4d142f180da046a171c29105163b3214bc2971dd10b5e2f585df0db909ae6ee826b1d310b3e4d1820b13050b2658282c1160505fe18c86c703fa05fa161c2c313390b1e331839d09f10b0e160899a857b17d42f686f4857700740088164856316ac0bd81fe810f0ef41d18086854b0d9c05141759642080451b416d82da05d20bbc177054a2ff20bbc6cf056105b60b6817685670e5c2c78798853f04fc14f42b18d9a2fea157c2971d79003621f800c855b0e6438e42a78dd214b438642a58da230ca151c3b30f710a86379909085130a841448bf085430d6c1aa8c04853f050c57c429b85d60d2a14cc68b056906861e081a08527051436882fa85130d5c5f6427b848e0aca13cc27b04ef012c13ac613047109ce30981ea84e30514438426f8b2a05143ed426d8bbe1b7a131c4350a39094e025804906290916813807300ce1122120c01102bd08f618c804d062d08ee10e8047062908d620380d6846708cc2a1853d184d08ce538853b14c108c616990a282e3184c308831a82db05c40b68b6a845b15242608fa4844f1e0c43c422184620c6a10ec31503fa08da10dc53d185d085643f87c483fb0c5430c831883f70e743e241f9808a057a0c6c06f0319)) (q (ReplayFast.packedGroup 6 0x231c47382051239001e003873f205e0e8419485e70bee087c36f88fb1de2099c75c4007800e3df439f83a1071a1aac48288c70642028c1b383531242241c2ca82e10e3a21fc44287210e5a09c448c88e7040a0bb448e867f123506ee0b78e3c83670d2c0d981bb037a35aa1a5c34b1b2606c46b6434b837206bc725433789521742194c90506431b3c490431d8cd20c7439a856b0aea1ca41bd865c863b0ddc1c087290ade1972181c68b0e6d0bee31a87cc81ab006c00880d485db05ec1aa86e9076a3d9a168c2c11ff10af637786eb01810a562d88741077a1cca13dc5b30e5d095e367835b034d012631986c90181006605780490031094e306803320260daa125c0731f7108fe2cc84b10b9d083e312823e84130bec37a401980320bb20a6c019029905f600c817c822f006408b41f3803219aa07ac01901e9079e00c8fa68193006406441b580321e22060c0190bf100ae00c802a809b0134060417580860d82042c4bf0b1a0f6202acf6d0696092a019c03300aa0212035c06b2201008601081751559026e02280690382026a0cac019077e095c17285d7032a079c1c48253005606d413d4149873e02f40f94027804e22fc55682031641049e00c80cb066d022671c8d6b033635d202ec04f143e0d6c50d404f86ba0d7c5c4403d88de118a01cc9ff143e080c4f54037803200dc0044029802a4182007c30316ba003c5754027804e08141058aa6804f29ec1088b1a8043008453d820f14010086102820913d900660148127007200a400c8021004e00f448f84bb0e7a16c43b782d102921e7c15e80ff1c5100a601480398112013c14a4029811200a449c8039052a15543b7805c809f156402742bd80320f7478c848d1e890abe2d8872e831f0f0439a412b8b66218a087ce13055e3bba069c7850a621dd2053c3bd0e6100a60448fdf003300f448f8019095e16641ef865f0d2a04aa00cc10f122600f448f80a70e92006416c85d2803300f448f8029057a165c06980a70be6179400c802701b619dc0c785e50bea1b744538899114a02f433186cd1bf5063e01e891f0e92013c2f685e505ba04740c786be857b00f4596891e831f110c32640298052043e01e891f009e006401384bb0b8616fc35080d5057900a646d831d01a600f448f80a70e92013c1ee802900420c842aa85470aa6237c46b83f1092e043c0c78e76864317942fa86dd07063d7c2328f46863b034c01e891f014e17cc2f28695106e19da069c03d123e029c05483a50d2a428a053c0d3113a034c49d803d123e12ec01e891f0d162cb42cb88ef127e1c9c4a1893d1262013c2f280210bea009c07380a701fe156417b86dd092e1b3471342bd804200247b940d3824e0af406982d185ee052424b88d9040623d2069c03d123e013c2ac80d2857b00f448f873d0d1612ec00c80270e4e0af434a82db01b60b446f78913119202f447e42d19226248c33188fc857b0af478483c71dc50af6069804f0042009c0e980ff0235017602e8938824304846d3412b800e11c2090c40d1b75034e0538121118900f601e83c5070d00f609583bd0e7e225c16e80d3097212cc0108019004e028c43280db079e0a9415e868b01fe044c0e9803c825704ac47740d3870e225c1e7873f05ba008401382a5057a028c34580ff0236074c01c80d2825716d409542cd8b7a1fac42242bd8e7e0ef404687310b660af2069c2f705ba1cfc010802701a6025c08d8551057a020407f42ab8b1e1b447b7428f87421f42142c393104509861cc8f75105108e604b81dc845312642c24121814e23bc10688ae821f22ac46f816f1189034e1ee84b908ed02fe25a903c814f029c45b820111a5029e10382031155013e39e804f0ba102963a087e4809f12d401e403f8b5e147201ec2f70073013c2058038807716cc28e403988020c7420380210032027c1ee804f084600e4053803d063a17b42f28021003200ec750803f0222042476d8e1d121608e405282d11d820a2c480403f821e0c7201dc3dd009e108c18e803b007e3b0401e80a7017e034a087c4070032008404e40d3863a101c00c8cd0817f17b41ee80210222043c76d8de91216093c13282cd11f900ee0278423014e0c742038021003202741ee8109021e00ea01fc04f0846029c01e831d080e0f740108019017e1eac3e580d31db6027401f81091bd23874132832881a7029c18e840700420064088809c817f0f740278423014e0c7420380e104c202fc76d811101a637a411486ad1e45034e00c802701a502fe1ee802106ea00fc6f440a7809e0f74200840b08461074788405b85ba028a01ec03d009e1074211840b017e0f7435886b51e2100f61e2803d017e013c2058423083a0f7402d80a7078e1abc76d40a7878e3b5a02dc04f083a108c20584070bda17941ee805b0c9a3c4202dc31d021e04240278423081602fc20383dd050a0eac01dce1d07ba37a4053803b00420064147884d1cf639543d2805b024207a43c5888f09bd0a16211840b07ba1abc77c40bf817e013c18e80190042101c04e832107560aac14243ab880e0c74010884d00320a3c04e804f0bda17941ee906f140a12ec272852107550c8620583dd08463c9a155c0bf063a0f7408883c708650a161ee83fe824f22441018892817f0f741fb405d92760f8c49f404f880e17b42f2864d063a) (ReplayFast.packedGroup 6 0x22c093402f842607dc01743a181220e8200cc01903b500be109828f005d12a608c88350239129639f82a487571cfc02d426d8bd609b21abc4ab0755023e1ab86e9011d1016021904681a312cc068867508e90ede1db887a844f0bb411382a687c31cfc34583e10786016c851837b13b2101415a429b830a0a6a250c58d04290f2e25083ca802300540088196894736540d78e4e894310742118488882f36ac18284171b350f2e1e58da8893b004c33e415582aa2dba02ac055068d126e31c80c0857b066415e43c5878a0faa249c4b90235123e11d81d488e303c44e543f784420faa1cbc203166d0df65c782e117310c4e5158b1704022a8a15ec53504350a4e1558763052508960ef8fdb0561001e112873906fa0fdc00382bd0daa0c4a149c39705250ace159896905550e961c985910e350e86045802a82ab080c580415182a20554015437d8a9613041be42ad97a602f456b41ff8e1e13d4385415792b200e451581ff09761d242d785cf0b0219fc16e88470a9a06f405183530a4e0bdc1568a0b14d6299c4f98811034e055c8518711091e1b345178a3b149e0e841db825514820b840a284d6855b20c42d781bd05ba1d2433f90a307420e9423883e314da28cc1568a4488e30f8c4fb43a587c629ca156c0bd08a6125c16342738236096612c811c83ff28ac01c81b50e92211c29382dd097620c40ff8a691416299453585ab052a219c85181e30e221b9c4f985810b2e0e845338a410dc2058425f86cd0556051440e8e5d102609cc23e84fc83ff28ac0d38a2b007206d416e81ff10ce428c2cb83a1074907fe0da84bb03fe165c4bb41ff83c6126c2c8871105ba3f7c14a90a30cf21b9c1d084710b5612745368a33147a29142298663076e039c36782ad10fe1e7440785dd03fe13dc249449d8b56078c24785910e2212fc366849d08a609cc330862b10fe20b43af871d0e121194529449d93ea28c43bd8a4289370b7453b8a3913fa219c8518597074229cc5258499855625a43d6448f873e0e744f6448b892e0bda12cc3b304b111c651a89f914de1dec5234215897e0852085c6630216205a1d2c3a514010ee63318817017a042e085888684e716a44c6408187721cfc3458471010107ce2d8873d05b612ec1e080930e6a07cc37686f10d061afc13980c086bb1df41ae4117822e024a243c48707f9122679984251b550bc67db831f05e1121e125863b21260ada23bc8891055050e374831c827f04fc55d814315cd04fe09f814117f111c62b380a306f60cec15a41398c7204e2237c38506f60c621d6c3ad07622cf21bec59f0cb20df2231c96b017a2612230c0f101e600aa163c6cf058d0e964f48a1514061dec5074221874a1f42043c73f010d056e36d815b04410a1e1438970887f150429f853914b90d76388835c886b1cfc21a43f78e720fda01ec199007906561d3819481d310b4074407d882a01f221ece291d920a2c77142d1871e0b4221ac6830869067634180c0821f36c4742819d1cbd0026004810e87f318bc1fc4435877a001a219c6d116d1094e0c5825284e7183c139441b8ad642820d0c5b30341103602284e2881701a4036886284ff424c33d834c84f309e413f44018fd2146a1ffc54b10c50fde11282bd01821a1c13d43e7980630041f18bfe820b15b408243df8982146c03b908e80a301444be8967027e271a1eecbe306aa2f821ecd04917e61b345f7435986b22e4a1a0c56d06810bf632e80c0824306dc45640d781ae04820b1c01d0022058a10dc2fd043629d21e7c5550fc908262aa843c827304e410442858d9e0a121bec5b30982167c39287290db20ddc1be80070afe1cd21d5c64b0d7d0896341822482af1cfc098415389823e94223815702a60fec015812708ae3f9a114c5a504510e3636681488717166c3a385cc864f1cf41fe863f064d0cae2cd89e6864f1a1c15743018bc20c9a16fc54d110503be172836501dd08562ee821484a71bcc29040eb891e18aa070c4430235035e213840f1e4d030e03987d8806718bc306803504a600cc3b387651f223f0c07e8ff701ae0384115903101860b7c075858b072a0954170832b06010ca612d80b2800f001c1944019800e006215ec007057906560038194824f001c0934117800e045a0f9c00703e503d600380f483cf001c0f340c9800e03220dac0070369030600380c08057001c015406180c243da1c4c9cf070f25e4101898e870712d42e842cd8b0e14fc2d2849b05990c562cb855e800f001c18a41bd8b3612ec8254007837a0e0c41b80068707225416e831486d7165c25a85530b910a161ad828486c31af432a86be860312fc2d4845306010d762c884530ad10c762c386cf10ea1e1201cc039063a29e42308b0a863b08041038a96854316cc15041498b260522155c145055506de20f81b68543062c15040178b2e005a112c73906390126112804886070f0c181406b888601aa1a5c611208905f61c0817c853b10d414e43298b660af4399432185d606148214009857e002471b828b1da90c5648488c70406239a148c5b10e6909c60e381d30a3d088e1d38314843f153c44141a78b622592047c58d0d9a14b40d340258e7a023a00fc54d0ba1005e2d785470b91002633c810f05220a347064007877a005c111801f044a009400383a5071600241f380da837b)))) (q (q (q (ReplayFast.packedGroup 6 0xb7e00c8ad685a3006456042c180322eda151c01917650a7600c8bae850b006424f426b80322bca134c0191811095e00c8bb4842b00645f3420980322d920f9c01916dd078e2d885d1062a173a075c093040e08345464093803230840f98093183e153c52c8b4f04022b62049cb4f03c630341f98c19003203ac52c816f0b5607cc610873d034e024c5f4882f0efa0eda049c0190a4e308428286e70dd2024c60341f38032220c610419f8dde067a0f1cad9169e078c60f80eb040229620f1c01905be3082075c019184212ec2d8886711061dbc10485810ab2305460d84bf0032303461081a717d216ac0f184eb18320c9c22980e7092e0fc468c80ea81d300d430080e882ab08a4041c019042a07cc10a80830b6206f412b85b1157e2bfc54483b102aa0b040d38ab484af080c58a4215878a020c10a82690b6212ec0d3873d1106219c3b781bd04120884293858104ae080c17b8b5f07c62da212bc35b0f0a095c44586e70dd2080c3f7809305a22c9a134c2690b6212ec39e8867037a0824110833315f60f8c5714269842a0d6c0d3873d1106219c29385810f0a095c44586e70dd21fbc04982d1156109860398e9a842b16c410a8261037a080c59c4261837a2b0a10ac2150406069c3b78b2507722cc210ac7170e2216c41c78a7d0976069c39e88670ede078c2d58209155e160455d86e1157a085408586cd08be3d1a0aac35b050a09842c88af705462ba2041c29d04d2020c00c8155186a2f7c25d85b10e7a082411080d1186230a41f18c2c82ab00640aa81f395fa080c5b541558d9e055410184bb0b62220c3b782090ab209ac5a9415591061cf43b784bb0aaa156457486e115be2bc424b8f4681070064134808302aa020c14e826905f612ec2d8820903e6080c59141f3861a0acc14980b5040607cc5a2430d84062da217dc4bb0b62220c43382090ab20ccc57a86e115f62b8c19386d107e2125c78a4083853a09a404182fb040608b217dc0831eee080c442881f05561b3c25d89030dc22c7c0688b5911061cf45b0855909163d1a041c083054d0b8e2998256854f0064551408392061b8425d86cf06b60a9c2968083110a1d74387873d04423d1c166c41f05ed0a9e577873d0ede08847a3848b15cd0a8e2588208853b006414e8397053a1cf425d82210ba215543b78203165e2ccc1f18b30853b006456085b10e7a1a7c11f8221157a2aec1f18ab884d72d6c1f18b6684d30f541fb423384660bda12cce8903ea38ba129c1a1053a094a11cc23916661b3459c42398d9e10ca117c1a10de61a1c11742338796109c2108488845f038c290422d80322c5a114c0191749089e1138bb90d9e2e32113c6cd0da22e42110c5590705084e00c8b8e842300645cc420b803226ba102c019182d07fe073897a83cb3ddc151887e832b028c1eb8131050505e61b780a282cb078c1ae41538c6e0d320a3c9bb20dd050e0c28bc480330b8c0a18205003220c40a182111615050e00c8831152e082c53c413d86ca065208cc2d307c1031e1df87ce818b0b8c18940858cda0d5a040c2d3010100ce21f8232805f103c0194003818e000c0624019a006021400c8213012e0b7425c8165023a02bc01783e1023100be04b855703ca111c17d844e8033400c00c820505ee07fc0178aa5059a2a72017c02f152500664c18213010a00bc16e81ff027a025c2ab84b902ca047400c8367160e2c64584814307c22c540a98118827b07fc0178b19160e0bdc1668b10810b021409e8205151d04f65818085810a400a069c0d304d609a421840d39d6a11e47734085810a034c23d8205153d006604b80190471046604b84b904b20592069c539010b084c04285b3077a034c39f805b0e660d4c373831d010a16cc10983bd0e7e1ccc373805b06a6034c2c3802f02321b3423e8abc81a707fc58c82051549021604280d3040a084c0ff802f045e1cfc152813d04521314578413d95fe2bec1138acc81a7084c0ff8085005e08bc0698229027a1dec543413d827a2d9a069ca8d16d212645b64085842600bc0ff822f010a034c0a3820516cd051e102813d96d2050c2528b3e81a70c3410284a504410216017821303fe08bc0428afb15ee050c2528ac8810b2a84017821303fe08bc37082a7094a089c0f184bf0b461b441ca830d159a034c11688cf0e22021410a887f110a04d409e814710261d7439f84c500b63d5416681d302f10a9e1098a8d0286129453f422f845e0e6c1fd82a708fb081459943fb840a2cd2153c20516720fec442875d054e129459542a78d9a0a9c22ac353075508be5618a7d157a2afc1ce87c510fe204c39f81df054a2ada110c14504422db42618b40844305141498085168907fe110821282f3115423e84ff02d205e40ea84df06a61fcc11781fe844f1b441aa822687f71f1459c422d959a20a45644153812e12b40a941e5812e12b4116844707f6079a0b2c097092504be0b281e5025d13160a18ac6858f114c16340d38b46034c56641438a620d540a144c386aa2b3a042c52901090a4e1708355052512f61608a8e802300441d98fb101b5046643a83ba81e303c408c80f3024e2d1c015447b8a722c4a1a1c3430c99115e37e8f3e86c7049450240f184b603c422b80cb01650d461a8836308f512de20a8f1a895709a44cd435d86ba0eda08cc11b0232) (ReplayFast.packedGroup 6 0x3b5a14dc29b05720aa476b86af1dc10a6e6c4829b05b10be631a80e305d2092416ccd8b0d5e363211ec23d13210a16805828485a721dc125811a844306dc08941658b2e155417c410387660452055c2dd05a6040c055899c82070b7410581b5136102ae0b280ab05ba082c16c82bf0ede266c4b689a704aa122c229810282cb0b744d441038cc61644186810305fd02ae16e820b0b620c8416e820b0e920dac11084b505b20b4c2e7801f209a16044d68165138225c44df89bd138626cc25f81e10b521b340554165935a055c19c816f040226044bd897912fa12fc0b24339962626644c7896b071a2612190c2dd04161d2425a87fe862b09246da430d873622e2085c203017a042c23e426b840609aa185c2dd07d50c161cf839d151d0bfe05e866308d909c6363849a84b304f456a4211842209c411080f38422074c17c81d3038e09c4108874905f6174425788470b3626b41b485970dc23de47ef8831005a03cc156822704b10bf61a0883c827304e439a42fb907a15b41a0867b007d0be62d888388487090c4c9427184e206064c1818112d90b3e167820305fd0b3e12186cd130109c60e98883042308441b38271012e0b3a138c21106ce0b3c117c21106ce0d940e381d3045208bc041422d90620e5c7bb8a8e84230fac10582a707ee0bec2ca836904261b3c04b8831061a0df410881c703a60d4c1dd826f10fe0b04390822d05da0c542d98863098219ec13842f7880e0fd2142c40705090ba621282f685c7108c17b42d187ca0bda163c53b05ed0b1621082f6857310ac17b42ad8a660bda154c41905ed0a7620a82f68537104417b429988120bda14bc54f079905962d681648517107c21440d9806a036212ec101080906f60de83f6833f16cc0cf425b8e7a0aba124c41d05ed057e24e80ff02bd091e84784c10801090e4be820313a508f64e8820312f5059e309816681cb099c303828b058a1f243e3885d01fa03920eec5af0485031e063898b040225d20d9c1dd0366055a106c9e307ed007600a801d013d07f63218637024103fe011801d01fd079e29a8c2a838711a418541b787e20bda0a4c30d0546052417d417f9ca206bc6cb40338066158c370816102ee0064731415b836e0be20a5c14b0241055625684651bc10486224812105ed05061a882f6827b0f8c17b41138a0a159428141098a860bda07bc76f02ad03d62b683ec81a70a5c06980f71dcd03ce231898e803300641ab8395028a10ca00cc01902820b42063c207041a25aa05cc305089a0bda055c71108a6142405c4037810212cc24a80c701560efc16a80f50d3a11c435480c7006e091c12484b902a20b941b2810902260aa407981dd05363f542ad84610aea056c17482fc82270b5434e810908e212cc15c837b0672044a07ac0c705aa00dc12383bf0d1611c409e815105ca0d9407a810982123ecc11d40f58d1604f41b283bf05aa11c401b824702a2092425c848701ea0b941df82d509720ae41bd81fd0c9a12e406bc0d705ed04f624a84b30102031c05540f58e6203ce19d834503cd031e16a8081018d00de0408037018f04f40aa4037810212cc24a80370d3a03cc07a80c6806f0efc14c8081097212cc24a803701eb0d94055c3f701060f2c10283b9117e0d7415682c6806f096c1c2808107ee070c19080ab00561b9c14e83850386097412d837b077e054411e81fd006e05fc36b80f5085d03ce04083bf0dce12e425983f70d3a1bc423882b7056a03cc1bd82e302a20d9401b42e387ee0a7611482fb053a0a8c18a82130b220b8a0f3c10903aa076c0f3855a885f19043198f830cee1ada216c2110626095c1be822d12c20c52110c7490441105e2a781d68827101c22f42ad855a0ee21ecc2fb07ee082a182c305082e0f642098d9c87c3068c6b7414d87c20804168403785ca0efc7b8831903fa05fc01b86d7029910a6233882110fa117a1c1c60d0455090e12185cc828305041c1419389a2064a1d7c3af0949104e20b84131b65105e18283d9085210446cf43d9885a10ac25b4305882e0c1421784191e2108e611c820707b1129e2538a85041a2d221afca87040e2b4a1acc43910ed04a62b68128836f0d7c1ac4121836e0482256cf0308ce3792253c20704022b42252c3b11609048609084210812367a22cc0b108b20aba251c56f1c0d127e04183d8893315bc44643cd86820f320b9c5df02e5113e3a08130871716bc2a7838a82f311cc0bc438d82820e321e7c5970e920f3a05fc559017d08ce2278232892f14b42194493894606e40d88d6e806300c42ce8b9488f707cc1e5820308f511e616b906e83570de40d5439387261c6a06cc42101b109ee13d83fc8327108c0c9883308f10a7e2d8823e8033006414f437d80320df20abc01902ad0ab600c82ac81b3006406c416d803205b20bbc01902ed0a2600c8288837f00640df448980322f0a23ec019165111ee00c8b0088f300642a2445f8032129a223c019159510fe00c8c0488670064538443180322f72213c01915f9103e00c8c1c87f7006454543f380322d0a1f0c019166d0f5e00c8b4c8797006461043b98032304a1cbc01917910e5600c8a48870700645fd435d80322fc21adc01914a10d5e00c89fa869b00645e5433380322c8218ec01917b50c5600c8bba862700645c3430d80322dea17dc0191779)) (q (ReplayFast.packedGroup 6 0x12ec04084b3092a003c1dc8817110e1d2c16f400f801e12ec02b810b054d020604084bb00ae0fdc0898495014e0a9a040c057097602041ec8113092a0a9c39f800f077a04ec18e85a70912114c073814310fe0044239822c82871e7440782b1092210c433c91168277164440b88870e960bfc22982568103015c25d83f702261254153813b0102029e2c981f30666029c104413b8b260f64134834d014f114c2ff40818976004415389f1096600da02bc4bb09660a8a01bc20102ad003e00883c30d1612ec089803700ae0ad404086370c82067c35b80a7004e12cc25d817b001d015e1bd8231028500de34583c30976044c1fb84b303da0cfc35491170e6202040be8057006e0492040c01107861a2c25d808080af12ec1fb84b3022607b434583c30022015c1bd8081827602041f54057897608c402b414389760faa089c4bb10620faa07bc3c71dfd03ce2d481b70226114c23b40ad84c619c420d904c812f156407b40858032082a005c00b015a36da00cc3eb051e0f6438b8033012e05dc2ae80850031025e0198083012e0eac114409786a600cc1f5873f054a0464216408d812e08ba042c2bd092e086a019c03307b1016e1db820480670fac01983bd01560c32019c71707d60a9c2d9808d0d0e10d4019817710620b041098145029100ce39f80ab0dc205dc0428033041612cc02d80f305e201e2096c0ab100d04363668998817302e4086412983a6027a088c0110239002e174800b1b4d02b60568f2080cb01941fc41098a160ff2069c10901a63772086cf13015a36b2083ce81034636b2081c507179902e614c82c51b41015635e8261024101066cc82c51e110046008819905ba00e2017cba117462a5c1598b8880230c2c39e830b053e055418584bb06161cf40ab8011008200bc02a830b0aaa156409081470d4e3a94059c22700f1023e14c82c51b4d01e60968f15015a36ba017c30b0ab2153c01780558422022c0e482d500f20f0402a407986160434083838505d60e84059856f10cd0106008815705b6010404580790392073c16a826a80f3022c088810d020e0c2c16d8129093201e41d08151028501e61b282e501660ca41c0837b047607040e6404182ae0044020830b09760c2c2e880b906ca076c0c3818b118600ba020c15700220c2c16d85590a9e12ec16a8079008215542ac836505ca023c0818633068a05ca081c36505ca0d0c326837702e207141a3407985b601e40fe8121049e09f4081415d9e720b146dc4093859a03b46d6401180220f54185408f8d621a9c1d4401182ae00440aa830b0aaa156416d808f012605740b38663151e04f41018b1282cf024c58c8203154905760ab81550022023c049815d15da080c5af415d85b6055c18581550aaa004404780930a0e0d441a982bf075a2c3c1e487ed110207ec1018ae681270b7416d809316e6198c5ce408f8616153c2aa855905ba023c0b3815d04b22b420aec2db05ba059c049830505ba024c2ca819702ba04f45d0415d9802303c0ef86cd02ba209a0cbc2dd1745059e1a98203154a0ec415f8167074a2b9a0b3c3b1057e16341c9408f8616153c2aa83531626059c0cb8a89151a023c53f41979632163c15f839305aa0eba0b3c2dd16150556441830a822b37040568f2a80ff01fc6da82e31b7101fe07682e91e9501de03b8da1001636d203bc2e9015a3c72008c30b02ae087c00881110e4e0c2c441809702220434083830b05ba0b6c0e7855500ee0c3c07e808300fe2e7a07ec17106360b5c326407f8d4e0c2c2aa82d505ba051c24f807f173a055424583dd01ce389a03fc2dd022901de1858107022201dc04b8555021a0b5416e82db165a01fc041849f0dc22e7c15480fd022b2c4c09e8b4881fb039c5be407f8ade15b40e781c905ce0e8419880b280ef0c2c0458097069e0c1c12d401182ae0c2c10f80770ab212ec008804182420c2c25d802f85b63ee4125810280230c2c0ab80770ab2087c1ed82db0616055c00881d502ce1ac434d80770ab2155435382d5049a12ec017804100fe41bc18884ed05ad01fe18b82908083051c0968ea5044d00be00280410c1a01fc177802f0b36051c39240418082001203fc48504561e9c3d780fd20ee01fc6bc8d851b361e5c6c8402f8dc2089c69a8e831b5e3c54698802f1d8d004618582d50976087c16d825f00220452096c2c5053501de10f830b02ae076c0d9812d032e01dc25d884701731ac405c421f82ae087c18541c38b5212820aac4ad038605521abc357035e066c6bd435787c238ea09cc1390e650d461c8838f151d09261248f37058a36da124c24905d236c21a2c3771f99081e5898201040e2b521a0c74306bd0cee0b8864c84d70d94172848f06ee0152110cf01016e3bd20bdc05707ee11ec40b88870e96198c2c8830b092a1aa413186af006e121c16f822108a60bfc223842704d61ba40bd426b85c6002c791422184d608220bdc8870e9621fc409859108a60bfc1fd8447084e05ec11042df8b220b7c102845305fd0066370801902c2398a190cdb1015a3c62186c73f08e50be623f84811c31098e25c84b50415029e39f80a6801b003413142d9888a1a6415b42b985c636ea154ce21016e38c213cc86507460e0413c429b9b4a0a646d74117822e1a0c0c7410985f20a6c084800b042202840ab84b30492) (ReplayFast.packedGroup 6 0x444008811b015e025c0b2806f00560054370823900fd0056056801480ff05fc0d88d7080ef05441b94029805205440b281608053025c004800f022200a4004800f002201dc0a381b50d7e046c13c80af03ba036a03bc00902a20dcc2494029801205540a8802906ad0026221800f0022053435f40018002002405c403182a605ea004c001021601da000c00100fe002409b8dc101da04dc7ac40098002024c0ae40018c6a424c3f4831f000205dc0048031030e1a5c35882b702360db408382c51af6060c6de4031806236b41748f3482ef1abc0004031858a0c52004cd65058a3892000c001001e0f6c0bb8635063e424c0a286990d6600dc16c813d00122702000c3db02ee13ac3f487b1212618d40a180b1030e00041208dc1058a3b147408e5b065a00c2097c00f025d05ae0b581728333184c09041939b1236841338d7e822b003c0a1410b826e0452075c0eb0d9a081a06bc13701ad008e08582e901da3d4200ac0150046083406d41738286059c0b28017036504ee14c8e84817702ec16682991e49031e169812081870a3422e40bb9e7602dc78a409d9e2e02dc79e4095891600da029c0110612030c08d4033818e02ea012c0531096083a006c0f3004a00340f9402581e605b4034806d007615b40a6813a801b003410880f3023a066404e8095008601140ec80250066391c725879105c63932019c4eb0066064c8a18de2806700cc28c82051ded00ce27580330f221abc0eb403382e63c2c12884d102de090a012c0f30422027402281d900860254019800d02da0474275819904061e3428c8791041200941058ecf152a2a7c19284d11e9d082e4d581e909a237ca012c193004a07a437e8df6804b2a7c09e80251535082610582e31cca0824721420b9cd23914104c3251341081626880271625080e079811d001a025402282031ca60b1c4d5420381e604740068043040607a46f384d11355080e079811d12d905ce77b8ef90326391a04ec0f3023a098c04e400d82da03cc08e815302e61304205840d03be003404e4201882621f411a41ff8c2a3e4a0fec4c103bd07ee07981f3829a050a086c2cf021a090a0f6c2c7048502961648203097a2a4200cc0a5003104b6096801883cb105c00c4097812e0062056c0ad0031078e17d8018817f02fc00c41e185fa006208bc1170031077e74b801883bb39b400c41d783ba00620e6c25b003103d607a8018838b116400c41c18ce6006200fc01f003106d625180188367078c00c4025804a00620d3c32b003106861578018833f0c9c00c419786d6006200bc0170031064614a801883170cdc00c4189847e00620c3c78f003105f63938018815302a400c417b965a00620bcc76f003105de33f801882e7100c00c416f9fbe00620b6c5af003105ae2e0801882d3151c00c41678aaa00620b2c553003105562a6801882a7165c00c41518ab200620a6c73d0031052639d8018828f1d0400c4145895e00620a1c5d1003105062e780188277173400c41378b8e006209ac59b0031049e2cc8018823b220c00c411980220d64130811a819b16c400c40c58c6a424c18f82b6810b11fc3138084811b006425887d680e7069c00c40718896050202dc219003100861de8178803301cc105801907d61cfc22a805b00421f540b6819106de39d2010c05b003201cc10583eb08aa0a9c1ec868b062620c40108255011a0d6c0388394811b0a9c2ca8201029a20341f9405b84160a3c1f54019854e016c1e28019045101c61cf81e10e22079200cc20b001e006403980110e7e04640fb80a306a6023408d811d01fe049c216818900e1016e105800f0022016c39f81191062028c046827280b7031403983d90b2a082c00c83c507ae10fc144835d076a0b840668f77026a21fc3ce872105da103c2d9854b026e05a419786e70606016c10a41378416076404681d6818b07dc1f5407387d6082c39f82a5018901c603985b307fd0136038804c80ab003c0088055023504c6008863505e104be00882d281f721cc13a86be801b070400640ef815623ca042c28505ed00fe09e80368067062c01f8033010a03ec0ed4085807e0212019c03f010a094c019403f826200cc0c585af0a9e171409b821104fe05ac431803f008a03bc2bc812e826f04c401986af026e153c0a041378a9e062c0eb81db06ca0a8415d82510341044e78f80b71e99042e15c8db681f70d9c1f540f38a9e02162a5808481cf193450281528067062c3798297054200ca05ec08f064100b61058fdf106220540164037931e02f44e28387139e25e41058761006d02f64c780bd139e080c4bc40bd817a055c4bc8201131d02f610580bd079e277a05ec979041602f44e688d513c20e643e28885103e0aac22789ac817b0b841aa80bd13c209bc4bc40bd84160e2c4d6829312f1029622183368103023c78c40278102069c0134081804e12bc39e800f04c612540408fdf036a0a5405583bd106219e401686930dce11cc05e85970cfe059405289ad02ae149c100816f12f225c44bd81ff01e502f6257800f015603ec131810b13921b8408980e7050e02f409b40e793ba039c4de41139c2212ac719410b92f204f44be4081801e009c25780a702ca0202053c0c702ad02061318027095e003c02bc389027a090a013c20b001f12ec1ec800f0976044c0408026801f))) (q (q (ReplayFast.packedGroup 6 0x3c0a28007006e029c013802d12d5008e2af811c80433d0c14c8f2a803f003c0b9401589063852006c47f091a385a005c00700720026005814d019a065c004819101de07fc1de816f0156098c0038143003e05e4432812d08e6025c4d6903702c2049419e89c900a206ec19c400b829a03340cb8009032203bc0ff816f0d1e0ef40558263000e050c0438155023211cc04b81610242089c01e800b1cce397412e828b1b99002e113803d1cce380472e81bf1cad00260a680cd000e00343258117002a00440108009001a098c00a801101c2002a004c007029a0334006864b022e056c1b88015032e01cc011805b06fe0ddc0af849d01fe063400580070012110c10e80d10112055a011c073093a00343248015002200a40a682630d76192c2f8804904e203340cb8073000e002c004815f046d00560038033029a0334006864b022e001c0558020801b05e4131814d0d7e00440558007014d002e13181f2800f02fc00a8007033e001c005800f135a009c4c882ad036e0534790400b802a07ca003c0f302da069c003800b0dc207dc0fd8145000e03cc05f811d00ad002e006814d017e002c0798022801b002c00380f3017e00341f7802b028e04740f6810d022500ae07980bf03f60514003811d0055002e0fd8145000e02fc079811d0d5e002c015c1e3038e04b402b400b81e602fc0fd86af001603cc05f811d03f61abc35986990d4a05140039093088a3eec3f480c501aa07840f281db05ea0aec1b481eb0586034a003c0f303fa05640a984c109c202fc0b6802b048e001c1a5402b81e602fc0b6803f034e00aa01fc1fd023a04ac04d8070805703cc0fe815902a61304270826d017e05b40718fb700f608cc00d83df028a411418085148053053413186bf0d76192c0ce401582f200a400a802b02a201aa015c0f302a2067a00ac0f302a20f6c014814d017a054400a8167005500a600a815102ce00a40a2802b804e00fc5894029829a00a40e9812d002a05440bc8095047900a6079801503a626b40a881c5025a3c640db823c802b003c0be802b02a203cc014814d00aa059c007801102f2024404581cf0392074c00a817b0ada15c41738083009611e4056804c80970334237805300960de41bf813880a71afc35e836100a6018c30b8687018202743648318815b11e430c8f9308ae0272041c00f00220c6c07e86bf069203240d58222805705340b3800f002200a40e9812d0122073c00a80f30dc203ec002849f010639740158f0680a7013437c80ba805303cc00781510052014c0a680bc81533cc47a4829d1b89029678c82cd1e4d024e79782991e8d020674282cd1d1901fe09d8e7e80f701ec07682e91a7501ee62c82e318ad01de018855e802701dc0e4907300f6010c009801100e612a203dd02100ef03e4090403182ce059401880a100ee01ac0b28169033d01de066816902ca054c0a6817b0d3207340c7836280df05e40ab406b81ae0482026c04d04410156036807a809f003c0b5404d85320b3477c4031801e00c2025c31906360e9c187402f80d618dc19d402b85e62e22014c14d00a900560b380f302a2003c0088299058a013c097802b08ea06b4082802f03a6072c00a802905ce0da4078814b014a064c5b9402f801e013c01581dd036a114423a80cf019604140d6807f02a203cc0b3812f058a0a64008802f0002048400a80291b1e1a5c17783c71b46194402683ab0095013600782170241012e6298c4f1afe064c1f4812317a22f3c18281c2805f02d40b380f30022073c0e483a102660b9c1bc837f01060f4c017402b80fe0544079812f059a0a6400780110056048476d81d31df20f1c1d58b9c805701fc0a880f302ce013c0978299001e01dc015804d00960da4014404d83320bd4049864c809700ac0e881510532013c0798167025e01fc03b82c50022064c081820d005211e403a402b80fe054414c804f01e6059c0978081002201dc00a82c51b1e0eac1e38c0f05a200ac6bf819305961102015c07f02a20a640798167025e004403b801507560b146c783c71822003c088811b015e3144025802b03aa35dc03783e7064601346c1406f82a20a640798167025e01fc03b8011001e046c08880af002a0eac1628d8f078e3044025802b0332039a015cc0f01be01bc0158b49030a08941f3407783a6073c054861102e200440e9913d02ce03cc007814d02fa127c03b8ede815305443268a05012718c40e6408182a200440008edd03a63bec89e83c7173901fe0a880f302ce013c097829908ca119c09e80011bd607240808e7d1c3e07d4589407b801e004418483070d79013e0a8814d01e6003c008804f05a60b3414c8f2680ef03dc5ce404f82a20534307868f140a0682014c011001e03cc0a880c702a20a6400780f30052014c04040298012003c008811b0b6e002400781490dc202ca00ac299058a3622004c009012e0054014815502ca054406c8011001e046c088804f0152051c37086bf036a09e40ee8227007a01ec72e404f801e0dcc02e804f07a2068c739404f835e06e472440158052059400780110222025c00a80a9028e1b8435f81b504ee09e40ee807b044e36bc2328201027e35a200ac16502a2058403b8097001e0444014816502a20054067805d1b2235ac232813e802b01dc04b8015009e022200ac077001e) (ReplayFast.packedGroup 5 0x2dc79f814f000a007c2af80331be211ac01081c1026a1a3c7a2803b1e120a0423c8ec90186024a01dc00f000200bc001800708b6007c2af851302ae004c0d880dd1cbd00ce003800f000200bc001845b003e055c03480430252037478481b11cbd00be00385110071000e0078f1900223b8c0008069016e3cfc0a7800500063c24094884d0086397c0198df08007003c0008f19016e3cfc0a780050c1a00447718007000637c408080431c52047c1e3805f087a1f8c7644003801e00447718001000e09940f887ab0eee05cc001855f03d2144c0178e5e806f003c0b9800102ea001c2af81b5011a055c28982cd05323c9c6f680350362004c06e8e58806b004408a84430002006414c8069029e21347708e591d4600ce13283750f561ddc7fe40279e32119c6f6401985323bfa000c019008e000200cc001003201b4128800f00221e4435e4019800e00e4003800f000200640b68017004e00cc0c4815680670474003819b00663962013c16d000e000400c818902ae066c0d28026806709048804027801e0a6472f8045001e005c08e80071cbe3c2412081288003009c00080ed059a36c2000c019006a36c46dd80010c6e18c431a86331b0e370c6d380a908fe13ec1968032800300d46dd8db10532369c1ed80351b620a646d3831f006a36ec000868f1b8636c401e8d66800300d46dd803f1b620a646d3800108ca00ec0f7869b023600da01dc03b006a36c414c8da70a1e09ea01fc0351b62023c01d8127007d00d61628f3f000e01bc01d80bd01623d241ed801721263b243d88035000e00640d4810f00c201040b187b5066a0bbc7e18383000900fe0848140807b120c004403b804e092200cc019004e3a1200cc04d003235f4024803d086e39fc01d8e9301b21a3c748403b80b200ec22d8084807b062c01d401980760064024403b807a012401f804d0096019c221849501ea10ec01d8e8b000e055c27480991c7e077c6e784d108ce079a026c03f008e00f2025ce05087639fc240800880930124746828b1b9d012601e849501023a3424a80491c0a06fc73f8439028501260808244807f12540a1803d092a00fc040879100fd00fe21c84431cfe3a340df8e05051604046e7403d9afa0b1401a80d91d2200fc0aa80491afa1254746812101d200f2024c4371cfe01f43478e92808f001c050403f892a050a01ec7231ce100be06e801386a6011c02280070022028c009815b00ba00bc1a28f708073007c0114033a0624294032402d800e01da015c007013d0026015802d015600a40a6800700120ef40ca855e805b05e4003834102ad00ae0a6802702e500a60a68143004f)) (q (ReplayFast.packedGroup 3 0x560ab8207027a129a009c00f001a02f408e8009006200140de800d001e11e403c8007028e05e40758156801b003c0988009823a00b400780110012046c09081ef0a1e0732004c14d0001001608e800702da013c01140038012000c77a800d1e09000e17c80151df9000600781430016001c01c8001005e000c14c80070a26004c002811f1d8500160008513002600bc0018299001e02940a78ea3002e3cc40088ee1000e0014796868f0042119407280371c45004e000802f001e000c14c80a50086004c6f680270069001614c8001029e3a8c034812901ba00640128e588007003c000802f1e32004477180070006) (q (ReplayFast.packedGroup 2 0xb4379828280030604005811d001200c400380130002051c001830f01a20052001c11d0012003400980170202000c00080430056006c00386a3003a00c400281bd08f2003c0bc80da801f001c00881f900e9000e00081470d2e001c007837300ba000a00bc11d0012004c00081470d46001c018800f08ea) (ReplayFast.packedGroup 0 0x52000405581470146001c00590a30322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30431 : (runProg 6 (evenMask 217) (s30431,get4 s30431 0) p30431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h60 h64 h78 h79 h80 h84 h98 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s30431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z778 16),(R Z4922 u79 79),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1814 u103 103),Z5654,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z7050,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3874,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1146,(R (R Z5062 u78 78) u79 79),Z1146,Z1146⟩,⟨Z1984,Z6094,Z1984,Z1984⟩,⟨(R (R Z2812 u56 56) u63 63),Z7372,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z380,(R (R Z4260 u20 20) u84 84),Z380,Z380⟩,⟨Z1337,(R Z5185 u78 78),Z1337,Z1337⟩,⟨Z2212,Z6470,Z2212,Z2212⟩,⟨(R u60 Z3066 60),Z7706,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z536,(R (R Z4766 u8 8) u78 78),Z536,Z536⟩,⟨(R u93 Z1490 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6798,Z2329,Z2329⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4942 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u34 Z1831 34),Z5745,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2578 49),Z7142,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4016 u8 8),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1180,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1180,Z1180⟩,⟨(R Z2052 u8 8),Z6170,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u120 Z2876 120),Z7533,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4306 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,(R Z5217 u79 79),Z1360,Z1360⟩,⟨Z2239,Z6586,Z2239,Z2239⟩,⟨Z3196,(R Z7781 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z569,(R (R (R Z4787 u8 8) u20 20) u84 84),Z569,Z569⟩,⟨(R u93 Z1527 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6851,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3756,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z959 u20 20),Z4982,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1863,Z5958,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z7207,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4096,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1203,(R Z5122 u78 78),Z1203,Z1203⟩,⟨(R u109 Z2110 109),Z6262,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z7599,Z2893,Z2893⟩⟩,⟨⟨Z472,Z4536,Z472,Z472⟩,⟨Z1401,(R Z5252 u79 79),Z1401,Z1401⟩,⟨(R u60 Z2261 60),(R Z6650 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u127 Z3300 127),Z7810,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z593,(R Z4819 u8 8),Z593,Z593⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5423 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2467,(R Z6877 u64 64),Z2467,Z2467⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5016,Z1095,Z1095⟩,⟨(R u34 Z1931 34),Z6022,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2744,Z7272,Z2744,Z2744⟩⟩,⟨⟨Z314,(R Z4170 u78 78),Z314,Z314⟩,⟨(R u29 Z1255 29),(R Z5152 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u98 98),Z6394,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2995 u124 124),(R Z7659 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4741 u8 8),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1434 u20 20),(R (R Z5285 u79 79) u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2293 u124 124),(R Z6710 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3337,(R Z7848 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4874 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6984,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z784 16),(R Z4927 u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u34 Z1819 34),(R Z5682 u103 103),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z7087,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3878,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1151,(R (R Z5067 u78 78) u79 79),Z1151,Z1151⟩,⟨Z1994,Z6114,Z1994,Z1994⟩,⟨(R u120 Z2820 120),Z7380,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z386,(R (R Z4270 u20 20) u84 84),Z386,Z386⟩,⟨Z1347,(R (R (R Z5196 u20 20) u79 79) u84 84),Z1347,Z1347⟩,⟨Z2219,Z6486,Z2219,Z2219⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7711 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4772 u8 8) u79 79),Z547,Z547⟩,⟨(R u93 Z1496 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z6820,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R (R Z4946 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1835,Z5777,Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R Z7151 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4050 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,(R Z5092 u78 78),Z1186,Z1186⟩,⟨Z2067,Z6190,Z2067,Z2067⟩,⟨(R u120 Z2880 120),Z7541,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4334,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1374,(R Z5230 u79 79),Z1374,Z1374⟩,⟨Z2243,Z6602,Z2243,Z2243⟩,⟨(R Z3208 u125 125),Z7789,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z573,(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103),Z573,Z573⟩,⟨(R u93 Z1533 93),(R (R (R Z5374 u20 20) u84 84) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z6856,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z4986,Z980,Z980⟩,⟨(R Z1867 u98 98),Z5978,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2660 120),Z7240,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z276,(R (R (R Z4128 u20 20) u78 78) u84 84),Z276,Z276⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5131 u78 78),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u34 Z2138 34),Z6350,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u113 Z2934 113),(R Z7611 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z480,(R Z4590 u103 103),Z480,Z480⟩,⟨Z1408,(R Z5259 u79 79),Z1408,Z1408⟩,⟨Z2270,Z6666,Z2270,Z2270⟩,⟨(R u120 Z3310 120),(R Z7817 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z600,(R Z4836 u8 8),Z600,Z600⟩,⟨(R Z1628 u64 64),Z5438,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2482,Z6896,Z2482,Z2482⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,Z5023,Z1111,Z1111⟩,⟨Z1940,Z6038,Z1940,Z1940⟩,⟨(R u120 Z2762 120),Z7281,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4192 u20 20) u79 79) u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5159 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u98 98),Z6418,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z3009 60),Z7669,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,(R Z4745 u8 8),Z512,Z512⟩,⟨Z1451,(R Z5296 u79 79),Z1451,Z1451⟩,⟨(R u45 Z2312 45),Z6750,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3353⟩,⟨⟨(R u16 Z682 16),(R (R Z4904 u78 78) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5540,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2511 113),Z7003,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z793 16),(R Z4931 u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1823,Z5719,Z1823,Z1823⟩,⟨(R u113 Z2550 113),Z7115,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,(R (R Z3980 u8 8) u78 78),Z178,Z178⟩,⟨Z1158,(R (R (R Z5074 u20 20) u78 78) u84 84),Z1158,Z1158⟩,⟨Z2001,Z6134,Z2001,Z2001⟩,⟨(R u120 Z2868 120),(R Z7391 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z398,(R (R Z4278 u20 20) u84 84),Z398,Z398⟩,⟨Z1352,(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),Z1352,Z1352⟩,⟨Z2224,Z6514,Z2224,Z2224⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7770,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z561 u79 79),(R (R (R Z4776 u8 8) u79 79) u103 103),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1503 29),(R (R Z5350 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z6831,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,(R Z4958 u103 103),Z929,Z929⟩,⟨Z1849,Z5841,Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z7160,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4058 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R Z5103 u78 78),Z1193,Z1193⟩,⟨Z2071,Z6210,Z2071,Z2071⟩,⟨(R u120 Z2884 120),(R Z7545 u64 64),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4380,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z5238 u79 79),Z1388,Z1388⟩,⟨(R u60 Z2248 60),Z6617,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7796 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4797 u8 8) u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5382 u20 20) u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6862 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R Z986 u84 84),Z4997,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z7245,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,(R Z4146 u78 78),Z289,Z289⟩,⟨Z1235,(R Z5139 u78 78),Z1235,Z1235⟩,⟨(R u34 Z2151 34),Z6369,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u60 Z2962 60),Z7621,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z488,Z4656,Z488,Z488⟩,⟨Z1412,(R Z5270 u79 79),Z1412,Z1412⟩,⟨Z2277,Z6681,Z2277,Z2277⟩,⟨Z3320,(R Z7822 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z607,(R (R Z4851 u8 8) u103 103),Z607,Z607⟩,⟨Z1650,Z5458,Z1650,Z1650⟩,⟨(R Z2486 u80 80),Z6951,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z5037,Z1133,Z1133⟩,⟨(R Z1971 u98 98),Z6058,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u120 Z2774 120),(R Z7331 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z329,(R Z4214 u79 79),Z329,Z329⟩,⟨Z1315,(R (R Z5166 u78 78) u103 103),Z1315,Z1315⟩,⟨Z2197,Z6434,Z2197,Z2197⟩,⟨(R u127 Z3043 127),(R Z7686 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z522,(R (R Z4754 u8 8) u78 78),Z522,Z522⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5313 u20 20) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6761,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3363⟩,⟨⟨(R u16 Z686 16),(R Z4911 u78 78),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1770,Z5603,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z7015 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4938 u20 20) u84 84),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1827,(R Z5730 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z7124,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3992 u8 8),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1172,(R (R (R Z5078 u20 20) u78 78) u84 84),Z1172,Z1172⟩,⟨Z2032,Z6150,Z2032,Z2032⟩,⟨(R u120 Z2872 120),Z7505,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4286 u20 20) u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1356,(R (R (R Z5206 u20 20) u79 79) u84 84),Z1356,Z1356⟩,⟨Z2235,Z6571,Z2235,Z2235⟩,⟨(R Z3181 u64 64),(R Z7775 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z565,(R (R Z4782 u8 8) u79 79),Z565,Z565⟩,⟨(R u29 Z1507 29),(R (R Z5358 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),(R Z6838 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z4964,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,Z5899,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z7177,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z4082,Z256,Z256⟩,⟨Z1198,(R Z5117 u78 78),Z1198,Z1198⟩,⟨(R u120 Z2075 120),Z6238,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2889 120),(R Z7565 u64 64),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z463,Z4516,Z463,Z463⟩,⟨Z1394,(R Z5245 u79 79),Z1394,Z1394⟩,⟨(R u60 Z2254 60),(R Z6626 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7803,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4805 u8 8) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1580 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2444 16),Z6869,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z5010,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z6006,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),(R Z7264 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4156 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1242 120),(R Z5146 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2165,Z6378,Z2165,Z2165⟩,⟨Z2989,Z7653,Z2989,Z2989⟩⟩,⟨⟨Z501,(R (R (R Z4735 u8 8) u20 20) u84 84),Z501,Z501⟩,⟨(R u60 Z1423 60),(R Z5278 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2286,Z6690,Z2286,Z2286⟩,⟨Z3327,(R Z7836 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z614 u80 80),(R Z4862 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1657 u80 80),Z5474,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2495 49),Z6966,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R (R (R (R Z5057 u20 20) u78 78) u79 79) u84 84),Z1142,Z1142⟩,⟨(R Z1975 u98 98),Z6078,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2787,Z7363,Z2787,Z2787⟩⟩,⟨⟨(R Z349 u103 103),(R Z4236 u79 79),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1327,(R Z5173 u78 78),Z1327,Z1327⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,⟨(R u60 Z3056 60),Z7699,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z530,(R (R Z4759 u8 8) u78 78),Z530,Z530⟩,⟨(R u93 Z1485 93),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6771,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3376⟩,⟨⟨(R u16 Z733 16),(R Z4915 u78 78),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1791 u33 33),Z5618,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2521 113),(R Z7026 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z780 16),(R Z4924 u79 79),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1815,Z5656,Z1815,Z1815⟩,⟨(R u49 Z2526 49),Z7065,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3875,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1147,(R (R Z5063 u78 78) u79 79),Z1147,Z1147⟩,⟨Z1987,(R Z6098 u64 64),Z1987,Z1987⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7374,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z382,(R (R Z4261 u20 20) u84 84),Z382,Z382⟩,⟨Z1344,(R (R (R Z5193 u20 20) u79 79) u84 84),Z1344,Z1344⟩,⟨Z2213,Z6474,Z2213,Z2213⟩,⟨(R u60 Z3067 60),Z7707,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z537,(R (R (R (R Z4768 u8 8) u20 20) u79 79) u84 84),Z537,Z537⟩,⟨(R u93 Z1491 93),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4943 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u34 Z1832 34),(R Z5753 u103 103),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2579 49),(R Z7144 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4020 u8 8) u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1181,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1181,Z1181⟩,⟨(R (R Z2053 u8 8) u56 56),Z6178,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2877 120),(R Z7538 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4308 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1368,(R Z5220 u79 79),Z1368,Z1368⟩,⟨Z2240,Z6590,Z2240,Z2240⟩,⟨Z3197,Z7782,Z3197,Z3197⟩⟩,⟨⟨(R u16 Z570 16),(R (R (R Z4788 u8 8) u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6852,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),(R Z4983 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1864,Z5962,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z7220,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4102,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5125 u78 78),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),Z6270,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R Z7604 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,Z4548,Z475,Z475⟩,⟨Z1404,(R Z5253 u79 79),Z1404,Z1404⟩,⟨(R u60 Z2262 60),Z6654,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u120 Z3304 120),(R Z7811 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z594,(R Z4824 u8 8),Z594,Z594⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5426,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2472,(R Z6880 u64 64),Z2472,Z2472⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1101,Z5019,Z1101,Z1101⟩,⟨(R u34 Z1935 34),(R Z6026 u64 64),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2754,Z7275,Z2754,Z2754⟩⟩,⟨⟨Z315,(R Z4172 u78 78),Z315,Z315⟩,⟨(R u29 Z1260 29),(R Z5155 u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2184 u98 98),(R Z6398 u64 64),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2996 u124 124),(R Z7666 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z509,(R Z4742 u8 8),Z509,Z509⟩,⟨Z1440,(R (R Z5286 u79 79) u103 103),Z1440,Z1440⟩,⟨(R Z2294 u124 124),(R Z6730 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3339⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4877 u8 8) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u34 Z1723 34),Z5521,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2508 113),Z6985,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z787 16),(R Z4928 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u34 Z1820 34),Z5693,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2531 49),Z7100,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z172,Z3879,Z172,Z172⟩,⟨Z1154,(R (R Z5068 u78 78) u79 79),Z1154,Z1154⟩,⟨Z1995,Z6118,Z1995,Z1995⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7382 u64 64),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z389,(R (R Z4272 u20 20) u84 84),Z389,Z389⟩,⟨Z1348,(R (R (R Z5197 u20 20) u79 79) u84 84),Z1348,Z1348⟩,⟨Z2220,(R Z6490 u64 64),Z2220,Z2220⟩,⟨(R (R u60 Z3074 60) u64 64),Z7712,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4773 u8 8) u79 79),Z548,Z548⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5342 u20 20) u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2334 45),Z6821,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R (R Z4947 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1836,Z5796,Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z7152,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4052 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1187,(R Z5093 u78 78),Z1187,Z1187⟩,⟨(R u120 Z2068 120),Z6198,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2881 120),Z7542,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z429,Z4336,Z429,Z429⟩,⟨Z1377,(R Z5235 u79 79),Z1377,Z1377⟩,⟨Z2244,Z6606,Z2244,Z2244⟩,⟨(R u127 Z3242 127),(R Z7790 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z574,(R (R (R Z4792 u8 8) u20 20) u84 84),Z574,Z574⟩,⟨(R u93 Z1535 93),(R (R Z5375 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6857,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u84 84),Z4989,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1868 u98 98),Z5982,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2666 120),Z7241,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z277,(R Z4132 u78 78),Z277,Z277⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5133 u78 78),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u34 Z2145 34),Z6354,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2942 u125 125),Z7612,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z481,(R Z4592 u103 103),Z481,Z481⟩,⟨Z1409,(R (R Z5260 u79 79) u103 103),Z1409,Z1409⟩,⟨Z2272,(R Z6670 u64 64),Z2272,Z2272⟩,⟨Z3317,Z7818,Z3317,Z3317⟩⟩,⟨⟨Z601,(R Z4839 u8 8),Z601,Z601⟩,⟨Z1639,Z5449,Z1639,Z1639⟩,⟨(R Z2483 u80 80),(R Z6900 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5027,Z1114,Z1114⟩,⟨(R u34 Z1943 34),Z6046,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u120 Z2764 120),Z7285,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4196 u79 79),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5160 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R u127 Z3037 127),(R Z7672 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z513,(R (R (R Z4751 u8 8) u78 78) u79 79),Z513,Z513⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5298 u79 79),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6753,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3355⟩,⟨⟨(R u16 Z683 16),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5543 u103 103),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2512 113),Z7004,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z796 16),(R Z4932 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1824,Z5720,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R Z7117 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,(R (R Z3984 u8 8) u79 79),Z180,Z180⟩,⟨Z1160,(R (R (R Z5075 u20 20) u78 78) u84 84),Z1160,Z1160⟩,⟨Z2003,Z6138,Z2003,Z2003⟩,⟨(R u120 Z2869 120),(R Z7394 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4280 u20 20) u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1353,(R (R (R Z5201 u20 20) u79 79) u84 84),Z1353,Z1353⟩,⟨Z2225,Z6518,Z2225,Z2225⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7771,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z562,(R (R Z4777 u8 8) u79 79),Z562,Z562⟩,⟨(R u29 Z1504 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z6832,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),Z4959,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1850,Z5845,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7164,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,(R (R Z4060 u20 20) u84 84),Z244,Z244⟩,⟨Z1195,(R Z5105 u78 78),Z1195,Z1195⟩,⟨(R u120 Z2072 120),Z6214,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2885 120),Z7546,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z455,Z4386,Z455,Z455⟩,⟨Z1389,(R Z5240 u79 79),Z1389,Z1389⟩,⟨(R u60 Z2250 60),Z6618,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7797,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4799 u8 8),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1564 29),(R (R Z5385 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6863,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z988,Z5002,Z988,Z988⟩,⟨(R u45 Z1873 45),Z5995,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2705,Z7258,Z2705,Z2705⟩⟩,⟨⟨(R Z294 u78 78),(R Z4148 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1236 120),(R (R Z5140 u78 78) u103 103),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u34 Z2154 34),Z6370,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2965,Z7625,Z2965,Z2965⟩⟩,⟨⟨Z489,Z4676,Z489,Z489⟩,⟨Z1413,(R Z5271 u79 79),Z1413,Z1413⟩,⟨Z2279,Z6682,Z2279,Z2279⟩,⟨Z3321,Z7825,Z3321,Z3321⟩⟩,⟨⟨Z611,(R Z4852 u8 8),Z611,Z611⟩,⟨(R Z1653 u80 80),Z5459,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2487 u80 80),Z6952,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,Z5040,Z1138,Z1138⟩,⟨(R Z1972 u98 98),Z6066,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u120 Z2775 120),Z7345,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z332,(R Z4216 u79 79),Z332,Z332⟩,⟨Z1321,(R (R Z5167 u78 78) u103 103),Z1321,Z1321⟩,⟨Z2198,Z6438,Z2198,Z2198⟩,⟨(R u127 Z3044 127),(R Z7687 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z524,(R (R Z4755 u8 8) u78 78),Z524,Z524⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5316 u20 20) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z6766,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3372⟩,⟨⟨Z696,(R Z4912 u78 78),Z696,Z696⟩,⟨(R Z1787 u33 33),Z5606,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2516 113),Z7016,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4939 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z5736,Z1828,Z1828⟩,⟨Z2575,Z7138,Z2575,Z2575⟩⟩,⟨⟨Z189,(R Z3994 u8 8),Z189,Z189⟩,⟨Z1175,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1175,Z1175⟩,⟨Z2035,Z6154,Z2035,Z2035⟩,⟨(R u120 Z2873 120),Z7514,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4290 u20 20) u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1357,(R Z5211 u79 79),Z1357,Z1357⟩,⟨Z2236,Z6574,Z2236,Z2236⟩,⟨(R Z3182 u64 64),Z7776,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4784 u8 8) u20 20) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1508 29),(R (R Z5363 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6848,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3738,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z936,Z4970,Z936,Z936⟩,⟨Z1854,Z5935,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z7183,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z257,Z4084,Z257,Z257⟩,⟨Z1199,(R Z5118 u78 78),Z1199,Z1199⟩,⟨(R u120 Z2076 120),Z6242,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2890 120),Z7571,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z466,Z4520,Z466,Z466⟩,⟨Z1395,(R Z5248 u79 79),Z1395,Z1395⟩,⟨(R u60 Z2256 60),Z6630,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u127 Z3293 127),Z7805,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4816 u8 8),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1581 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2453 16),(R Z6873 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3801,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5012,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z7267,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4160 u78 78) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1243 120),(R Z5148 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2174,Z6382,Z2174,Z2174⟩,⟨Z2992,Z7654,Z2992,Z2992⟩⟩,⟨⟨Z505,(R Z4737 u8 8),Z505,Z505⟩,⟨(R u60 Z1426 60),(R Z5279 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2289 u124 124),Z6694,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3328,Z7844,Z3328,Z3328⟩⟩,⟨⟨(R Z616 u80 80),(R Z4866 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1658 u80 80),(R Z5483 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2498 49),(R Z6970 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1143,(R (R Z5058 u78 78) u79 79),Z1143,Z1143⟩,⟨(R Z1976 u98 98),Z6082,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7364,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4254 u20 20) u84 84),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1330,(R Z5176 u78 78),Z1330,Z1330⟩,⟨Z2209,Z6458,Z2209,Z2209⟩,⟨(R u60 Z3060 60),Z7700,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z531,(R (R (R Z4760 u8 8) u78 78) u103 103),Z531,Z531⟩,⟨(R u93 Z1486 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6774,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3378⟩,⟨⟨Z741,(R Z4916 u78 78),Z741,Z741⟩,⟨Z1800,Z5633,Z1800,Z1800⟩,⟨Z2522,Z7028,Z2522,Z2522⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z781 16),(R Z4925 u79 79),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z7067 u64 64),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3876,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1148,(R (R Z5064 u78 78) u79 79),Z1148,Z1148⟩,⟨Z1989,Z6102,Z1989,Z1989⟩,⟨(R u120 Z2817 120),(R Z7376 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z383,(R (R Z4262 u20 20) u84 84),Z383,Z383⟩,⟨Z1345,(R (R (R Z5194 u20 20) u79 79) u84 84),Z1345,Z1345⟩,⟨Z2214,Z6478,Z2214,Z2214⟩,⟨(R u60 Z3068 60),Z7708,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z541,(R (R Z4769 u8 8) u79 79),Z541,Z541⟩,⟨(R u93 Z1493 93),(R (R Z5333 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6810,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4944 u20 20) u84 84) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u34 Z1833 34),Z5754,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2586 49),Z7147,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z194,(R Z4024 u8 8),Z194,Z194⟩,⟨Z1182,(R (R (R Z5086 u20 20) u78 78) u84 84),Z1182,Z1182⟩,⟨(R (R Z2055 u8 8) u56 56),Z6182,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2878 120),Z7539,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4314,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5222 u79 79),Z1369,Z1369⟩,⟨Z2241,Z6594,Z2241,Z2241⟩,⟨(R Z3205 u125 125),Z7784,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R Z4789 u8 8) u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1530 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2384 45),Z6853,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z962,Z4984,Z962,Z962⟩,⟨(R Z1865 u98 98),Z5966,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2628,Z7221,Z2628,Z2628⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4124 u78 78) u79 79),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5128 u78 78),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2116 109),Z6274,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2916,Z7607,Z2916,Z2916⟩⟩,⟨⟨Z478,Z4553,Z478,Z478⟩,⟨Z1406,(R Z5256 u79 79),Z1406,Z1406⟩,⟨Z2264,Z6658,Z2264,Z2264⟩,⟨(R u120 Z3305 120),(R Z7814 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z595,(R Z4829 u8 8),Z595,Z595⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨Z2475,(R Z6883 u64 64),Z2475,Z2475⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R Z5021 u103 103),Z1107,Z1107⟩,⟨(R u34 Z1936 34),Z6030,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R Z2756 u56 56),Z7276,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z316,(R Z4184 u78 78),Z316,Z316⟩,⟨(R u93 Z1281 93),(R (R Z5157 u78 78) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u98 98),Z6402,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2998 u124 124),Z7667,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4743 u8 8) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1442,(R (R Z5287 u79 79) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2302 45),Z6743,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4878 u8 8) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u34 Z1727 34),(R Z5524 u103 103),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2509 113),Z6987,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z789 16),(R (R Z4929 u79 79) u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u34 Z1821 34),Z5715,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z7106 u64 64),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z174,Z3881,Z174,Z174⟩,⟨Z1155,(R (R Z5071 u78 78) u79 79),Z1155,Z1155⟩,⟨Z1996,Z6122,Z1996,Z1996⟩,⟨(R u127 Z2831 127),(R Z7387 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z391,(R (R Z4274 u20 20) u84 84),Z391,Z391⟩,⟨Z1349,(R (R (R Z5198 u20 20) u79 79) u84 84),Z1349,Z1349⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),Z7725,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4774 u8 8) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1500,(R (R Z5345 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2335 45),(R Z6828 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨Z908,Z4956,Z908,Z908⟩,⟨Z1837,Z5805,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7154,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z218,(R Z4054 u79 79),Z218,Z218⟩,⟨Z1191,(R Z5097 u78 78),Z1191,Z1191⟩,⟨Z2069,Z6202,Z2069,Z2069⟩,⟨(R u120 Z2882 120),Z7543,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4340 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R Z5236 u79 79),Z1380,Z1380⟩,⟨(R u60 Z2245 60),Z6610,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 Z3243 127),(R Z7793 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z575,(R (R (R Z4793 u8 8) u20 20) u84 84),Z575,Z575⟩,⟨(R u29 Z1554 29),(R (R Z5376 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6858,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z984 u84 84),Z4992,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1869,Z5986,Z1869,Z1869⟩,⟨(R (R Z2678 u84 84) u124 124),Z7242,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z285,(R Z4134 u78 78),Z285,Z285⟩,⟨Z1229,(R Z5136 u78 78),Z1229,Z1229⟩,⟨(R u34 Z2147 34),Z6358,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u60 Z2958 60),Z7614,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z483,(R Z4625 u103 103),Z483,Z483⟩,⟨Z1410,(R Z5263 u79 79),Z1410,Z1410⟩,⟨Z2273,Z6674,Z2273,Z2273⟩,⟨Z3318,Z7820,Z3318,Z3318⟩⟩,⟨⟨Z605,(R Z4840 u8 8),Z605,Z605⟩,⟨Z1643,Z5455,Z1643,Z1643⟩,⟨(R Z2484 u80 80),Z6914,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1119,(R Z5029 u103 103),Z1119,Z1119⟩,⟨Z1948,Z6050,Z1948,Z1948⟩,⟨(R u120 Z2772 120),Z7312,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4210 u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1304,(R Z5163 u78 78),Z1304,Z1304⟩,⟨Z2193,Z6426,Z2193,Z2193⟩,⟨(R u127 Z3038 127),Z7680,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z518,(R (R (R (R Z4752 u8 8) u20 20) u78 78) u84 84),Z518,Z518⟩,⟨(R Z1462 u124 124),(R Z5301 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),Z6757,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3357⟩,⟨⟨(R u16 Z684 16),(R Z4906 u78 78),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5593,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2513 113),(R Z7008 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4935 u79 79),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1825,Z5723,Z1825,Z1825⟩,⟨(R u113 Z2553 113),Z7119,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,(R (R (R Z3986 u8 8) u20 20) u84 84),Z182,Z182⟩,⟨Z1165,(R (R (R Z5076 u20 20) u78 78) u84 84),Z1165,Z1165⟩,⟨Z2030,Z6142,Z2030,Z2030⟩,⟨(R u120 Z2870 120),Z7493,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4282 u20 20) u84 84) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1354,(R (R (R Z5202 u20 20) u79 79) u84 84),Z1354,Z1354⟩,⟨Z2229,(R Z6530 u64 64),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7773,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4778 u8 8) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1505 29),(R (R Z5353 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z6834,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3733,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z931 u84 84),Z4960,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1851,Z5855,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z7165,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z4078,Z247,Z247⟩,⟨Z1196,(R Z5109 u78 78),Z1196,Z1196⟩,⟨(R u120 Z2073 120),Z6218,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2886 120),Z7547,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z459,Z4388,Z459,Z459⟩,⟨Z1391,(R Z5241 u79 79),Z1391,Z1391⟩,⟨(R u60 Z2252 60),Z6619,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7798,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z579,(R Z4803 u8 8),Z579,Z579⟩,⟨(R u29 Z1565 29),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6864,Z2435,Z2435⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z5004 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1886 45),Z5998,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2708 113),Z7259,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4150 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 Z1237 120),(R Z5141 u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u34 Z2156 34),Z6371,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2978,(R Z7629 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z499,(R (R Z4733 u8 8) u78 78),Z499,Z499⟩,⟨(R u60 Z1417 60),(R Z5272 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2281,Z6683,Z2281,Z2281⟩,⟨Z3323,(R Z7831 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z612 u80 80),(R Z4857 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1655 u80 80),Z5464,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),(R Z6958 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨(R Z1973 u98 98),Z6070,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u120 Z2776 120),(R Z7352 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4220 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1322,(R (R Z5170 u78 78) u103 103),Z1322,Z1322⟩,⟨Z2199,Z6442,Z2199,Z2199⟩,⟨(R Z3049 u124 124),Z7697,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z525,(R (R Z4757 u8 8) u78 78),Z525,Z525⟩,⟨(R u29 Z1483 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6768,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3373⟩,⟨⟨(R u16 Z729 16),(R (R Z4913 u78 78) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1788 u33 33),Z5608,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2518 113),Z7017,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4940 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u34 Z1829 34),Z5738,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2576 49),Z7139,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4008 u8 8),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1177,(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),Z1177,Z1177⟩,⟨Z2041,Z6162,Z2041,Z2041⟩,⟨(R u120 Z2874 120),Z7531,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4294 u20 20) u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1358,(R Z5213 u79 79),Z1358,Z1358⟩,⟨Z2237,Z6578,Z2237,Z2237⟩,⟨Z3183,Z7777,Z3183,Z3183⟩⟩,⟨⟨Z567,(R (R (R Z4785 u8 8) u20 20) u84 84),Z567,Z567⟩,⟨(R u29 Z1509 29),(R (R Z5364 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6849,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z957 u20 20),Z4972,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1861,Z5939,Z1861,Z1861⟩,⟨(R u113 Z2614 113),Z7185,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z4088,Z267,Z267⟩,⟨Z1200,(R Z5120 u78 78),Z1200,Z1200⟩,⟨(R Z2078 u103 103),Z6246,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2891 120),(R Z7577 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z469,(R Z4524 u103 103),Z469,Z469⟩,⟨Z1396,(R Z5249 u79 79),Z1396,Z1396⟩,⟨(R u60 Z2258 60),Z6634,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7806,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4817 u8 8),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5410 u20 20) u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2456 u64 64),Z6874,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5014,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u34 Z1925 34),Z6014,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2731 u125 125),Z7269,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4164 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u120 Z1247 120),(R Z5150 u78 78),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2178,Z6386,Z2178,Z2178⟩,⟨(R Z2993 u124 124),Z7655,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4738 u8 8),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1429 60),(R Z5280 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2291 u124 124),(R Z6698 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3333,Z7846,Z3333,Z3333⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4868 u8 8) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6975,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1144,(R (R Z5060 u78 78) u79 79),Z1144,Z1144⟩,⟨Z1978,Z6086,Z1978,Z1978⟩,⟨(R Z2810 u56 56),Z7365,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4256 u20 20) u84 84),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1335,(R Z5178 u78 78),Z1335,Z1335⟩,⟨Z2210,Z6462,Z2210,Z2210⟩,⟨(R u60 Z3061 60),Z7701,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z533,(R (R Z4761 u8 8) u78 78),Z533,Z533⟩,⟨(R u93 Z1487 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z6778 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3380⟩,⟨⟨Z742,(R Z4919 u78 78),Z742,Z742⟩,⟨(R Z1812 u103 103),Z5645,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2523 49),Z7029,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z783 16),(R Z4926 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R u49 Z2529 49),Z7082,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3877,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1149,(R (R (R Z5065 u78 78) u79 79) u103 103),Z1149,Z1149⟩,⟨Z1990,Z6106,Z1990,Z1990⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7377,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z385,(R (R Z4266 u20 20) u84 84),Z385,Z385⟩,⟨Z1346,(R (R (R Z5195 u20 20) u79 79) u84 84),Z1346,Z1346⟩,⟨Z2217,Z6482,Z2217,Z2217⟩,⟨(R u60 Z3072 60),Z7709,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z546,(R (R Z4770 u8 8) u79 79),Z546,Z546⟩,⟨(R u93 Z1494 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z6817 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,(R (R Z4945 u20 20) u84 84),Z883,Z883⟩,⟨(R u34 Z1834 34),Z5769,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2587 49),Z7149,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4044 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1184,(R Z5091 u78 78),Z1184,Z1184⟩,⟨(R (R Z2056 u8 8) u56 56),Z6186,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2879 120),Z7540,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4316,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,(R Z5223 u79 79),Z1370,Z1370⟩,⟨Z2242,(R Z6598 u64 64),Z2242,Z2242⟩,⟨(R Z3207 u125 125),(R Z7786 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u16 Z572 16),(R (R (R Z4790 u8 8) u20 20) u84 84),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1531 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R Z6855 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,Z4985,Z979,Z979⟩,⟨(R Z1866 u98 98),Z5974,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7239,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z273 u8 8),(R (R (R Z4126 u20 20) u78 78) u84 84),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5130 u78 78) u103 103),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2136,Z6278,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z7609,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z479,Z4556,Z479,Z479⟩,⟨Z1407,(R Z5258 u79 79),Z1407,Z1407⟩,⟨Z2269,Z6662,Z2269,Z2269⟩,⟨Z3306,(R Z7816 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z599,(R Z4831 u8 8),Z599,Z599⟩,⟨(R u16 Z1623 16),Z5436,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2478,Z6892,Z2478,Z2478⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,Z5022,Z1108,Z1108⟩,⟨(R u34 Z1937 34),Z6034,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2757 u56 56),Z7280,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z320,(R (R (R Z4190 u20 20) u79 79) u84 84),Z320,Z320⟩,⟨(R u93 Z1286 93),(R Z5158 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2187 u98 98),Z6414,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2999,Z7668,Z2999,Z2999⟩⟩,⟨⟨(R Z511 u78 78),(R Z4744 u8 8),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1445,(R Z5292 u79 79),Z1445,Z1445⟩,⟨(R u45 Z2308 45),(R Z6747 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4887 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5537,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2510 113),Z7002,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3680,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u16 Z790 16),(R Z4930 u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u34 Z1822 34),Z5718,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2549 113),Z7111,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,(R Z3902 u78 78),Z176,Z176⟩,⟨Z1156,(R (R (R Z5073 u20 20) u78 78) u84 84),Z1156,Z1156⟩,⟨Z1999,Z6126,Z1999,Z1999⟩,⟨(R u120 Z2867 120),Z7390,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z392,(R (R Z4276 u20 20) u84 84),Z392,Z392⟩,⟨Z1350,(R (R (R Z5199 u20 20) u79 79) u84 84),Z1350,Z1350⟩,⟨Z2223,Z6510,Z2223,Z2223⟩,⟨(R (R u60 Z3078 60) u64 64),Z7769,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4775 u8 8) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1502 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z6830,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4957,Z926,Z926⟩,⟨Z1838,Z5838,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z7155,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4056 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R Z5102 u78 78),Z1192,Z1192⟩,⟨(R u120 Z2070 120),Z6206,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2883 120),Z7544,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4352,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R Z5237 u79 79),Z1383,Z1383⟩,⟨Z2247,Z6614,Z2247,Z2247⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7795 u64 64),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4794 u8 8) u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1555 29),(R (R Z5377 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6860,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3495⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3793,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z985 u84 84),Z4993,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1870 u98 98),Z5993,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2681,Z7243,Z2681,Z2681⟩⟩,⟨⟨Z286,(R Z4141 u78 78),Z286,Z286⟩,⟨(R u120 Z1231 120),(R Z5138 u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u34 Z2150 34),Z6366,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u60 Z2959 60),Z7616,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z485,Z4652,Z485,Z485⟩,⟨Z1411,(R Z5266 u79 79),Z1411,Z1411⟩,⟨Z2275,Z6678,Z2275,Z2275⟩,⟨Z3319,Z7821,Z3319,Z3319⟩⟩,⟨⟨Z606,(R Z4850 u8 8),Z606,Z606⟩,⟨Z1645,(R Z5456 u103 103),Z1645,Z1645⟩,⟨(R Z2485 u80 80),(R Z6931 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,Z5036,Z1127,Z1127⟩,⟨Z1966,Z6054,Z1966,Z1966⟩,⟨(R u120 Z2773 120),Z7323,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4212 u79 79),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1307,(R (R Z5165 u78 78) u103 103),Z1307,Z1307⟩,⟨Z2196,Z6430,Z2196,Z2196⟩,⟨(R u127 Z3042 127),(R Z7684 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z519,(R (R Z4753 u8 8) u78 78),Z519,Z519⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5305 u79 79),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6759,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩,⟨⟨(R u16 Z685 16),(R Z4910 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z7011,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4937 u20 20) u84 84),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1826,(R Z5727 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z7120,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z185,(R (R (R Z3988 u8 8) u20 20) u84 84),Z185,Z185⟩,⟨Z1167,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1167,Z1167⟩,⟨Z2031,Z6146,Z2031,Z2031⟩,⟨(R u120 Z2871 120),Z7504,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z402,(R (R (R Z4284 u20 20) u84 84) u103 103),Z402,Z402⟩,⟨Z1355,(R (R (R Z5203 u20 20) u79 79) u84 84),Z1355,Z1355⟩,⟨Z2232,Z6570,Z2232,Z2232⟩,⟨Z3158,Z7774,Z3158,Z3158⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4779 u8 8) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1506 29),(R (R Z5357 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6836,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),Z4961,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1852,Z5879,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R Z7169 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z255,Z4080,Z255,Z255⟩,⟨Z1197,(R Z5115 u78 78),Z1197,Z1197⟩,⟨Z2074,(R Z6230 u64 64),Z2074,Z2074⟩,⟨(R u120 Z2888 120),Z7559,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z462,(R Z4392 u103 103),Z462,Z462⟩,⟨Z1392,(R Z5242 u79 79),Z1392,Z1392⟩,⟨Z2253,Z6622,Z2253,Z2253⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7802 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z580,(R Z4804 u8 8),Z580,Z580⟩,⟨(R u29 Z1567 29),(R (R Z5398 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2442 16),(R Z6868 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5007,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z6002,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z7262,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z296,(R Z4152 u78 78),Z296,Z296⟩,⟨Z1241,(R Z5143 u78 78),Z1241,Z1241⟩,⟨Z2159,Z6374,Z2159,Z2159⟩,⟨Z2982,Z7652,Z2982,Z2982⟩⟩,⟨⟨Z500,(R (R Z4734 u8 8) u79 79),Z500,Z500⟩,⟨(R u60 Z1420 60),(R Z5275 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2283,(R Z6686 u64 64),Z2283,Z2283⟩,⟨Z3326,Z7835,Z3326,Z3326⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4860 u8 8) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1656 u80 80),Z5466,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2491 49),Z6962,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5045,Z1140,Z1140⟩,⟨Z1974,Z6074,Z1974,Z1974⟩,⟨Z2785,Z7362,Z2785,Z2785⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4224 u79 79) u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1323,(R Z5172 u78 78),Z1323,Z1323⟩,⟨Z2204,(R Z6446 u64 64),Z2204,Z2204⟩,⟨(R u60 Z3054 60),Z7698,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z528,(R (R Z4758 u8 8) u78 78),Z528,Z528⟩,⟨(R u93 Z1484 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6770,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨(R u16 Z732 16),(R Z4914 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1789 u33 33),Z5610,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2519 113),Z7020,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4941 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u34 Z1830 34),Z5741,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2577 49),Z7140,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4014 u8 8),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1179,(R (R (R Z5081 u20 20) u78 78) u84 84),Z1179,Z1179⟩,⟨(R Z2051 u56 56),(R Z6166 u64 64),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2875 120),Z7532,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z406,(R (R Z4296 u20 20) u84 84),Z406,Z406⟩,⟨Z1359,(R Z5215 u79 79),Z1359,Z1359⟩,⟨Z2238,Z6582,Z2238,Z2238⟩,⟨Z3195,Z7779,Z3195,Z3195⟩⟩,⟨⟨Z568,(R (R (R Z4786 u8 8) u20 20) u84 84),Z568,Z568⟩,⟨(R u29 Z1510 29),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6850,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3741,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z958 u20 20),Z4981,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1862,Z5954,Z1862,Z1862⟩,⟨(R u113 Z2615 113),(R Z7187 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4094,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1201,(R Z5121 u78 78),Z1201,Z1201⟩,⟨(R u45 Z2084 45),Z6258,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2892 120),Z7598,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z471,Z4528,Z471,Z471⟩,⟨Z1400,(R Z5251 u79 79),Z1400,Z1400⟩,⟨(R u60 Z2259 60),Z6638,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7807 u64 64),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z585,(R (R Z4818 u8 8) u103 103),Z585,Z585⟩,⟨(R u93 Z1590 93),Z5422,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2466,Z6876,Z2466,Z2466⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,Z5015,Z1091,Z1091⟩,⟨Z1928,Z6018,Z1928,Z1928⟩,⟨Z2734,(R Z7271 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4168 u78 78),Z300,Z300⟩,⟨(R Z1248 u84 84),(R Z5151 u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2181,Z6390,Z2181,Z2181⟩,⟨(R Z2994 u124 124),Z7657,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4740 u8 8),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1432 60),(R Z5283 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2292 u124 124),(R Z6706 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3335,(R Z7847 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z618,(R Z4869 u8 8),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6981 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3873,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1145,(R (R Z5061 u78 78) u79 79),Z1145,Z1145⟩,⟨Z1983,Z6090,Z1983,Z1983⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7369 u64 64),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4258 u20 20) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1336,(R Z5181 u78 78),Z1336,Z1336⟩,⟨Z2211,Z6466,Z2211,Z2211⟩,⟨(R u60 Z3062 60),(R Z7704 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z534,(R (R Z4763 u8 8) u78 78),Z534,Z534⟩,⟨(R u93 Z1489 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6797,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3382⟩,⟨⟨Z750,(R (R (R Z4921 u20 20) u79 79) u84 84),Z750,Z750⟩,⟨(R Z1813 u103 103),Z5653,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2524 49),(R Z7030 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30431 ok30431)
