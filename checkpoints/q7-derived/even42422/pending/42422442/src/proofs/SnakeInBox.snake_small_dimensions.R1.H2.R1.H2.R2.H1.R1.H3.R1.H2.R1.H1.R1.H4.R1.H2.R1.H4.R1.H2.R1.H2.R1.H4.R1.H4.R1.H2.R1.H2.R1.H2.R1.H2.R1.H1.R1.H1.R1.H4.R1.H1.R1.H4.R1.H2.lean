import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s31701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 1286299) (lf 117657408552976) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 16845438984) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 9002839847275296391180) (lf 1990891) (lf 1990891))) (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 8265105198911463276568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638077637) (lf 1107970730417373204) (lf 15638077637) (lf 15638077637)) (node (lf 7315497005) (lf 130854232637496) (lf 7315497005) (lf 7315497005))) (node (node (lf 96216999387275) (lf 878296495940796446) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 95668115193886) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395921) (lf 1130531060959739942) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913337) (lf 9002983975657512042532) (lf 7986913337) (lf 7986913337))) (node (node (lf 17044108140563) (lf 1135019269370642508) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826971) (lf 1130538762373087342) (lf 1826971) (lf 1826971)) (lf 3408145))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 1302559) (lf 6420178589958019465240) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 140754333794312) (lf 1564857) (lf 1564857)) (node (lf 6778560549) (lf 135249460641806) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 963877532305375248) (lf 1006739467) (lf 1006739467)) (node (lf 10920940896786378440712) (lf 10469310492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5167996939) (lf 16845832248) (lf 5167996939) (lf 5167996939)) (node (lf 909415) (lf 127557308317776) (lf 909415) (lf 909415))) (node (node (lf 1187857) (lf 98966985670696) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 9298077834343338311710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 1130534360702631992) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072701) (lf 8707908129171172032550) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834823) (lf 6715299469142098378768) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 7527091332868290822190) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 114358336749576) (lf 15101304989) (lf 15101304989)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 6420241640352802766872) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1107970729880502284) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 91269531746326) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 918823944382414872) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059404) (lf 8264952078723155656732) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724082829) (lf 15973179502) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662547) (lf 17181769832) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026940553) (lf 11543085091) (lf 14026940553) (lf 14026940553)) (node (lf 134702322573477) (lf 11677319208) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 1130517868967493702) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640521278) (lf 1153035866970128452) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1253401) (lf 6641539514444890226704) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 1153012773199069192) (lf 14967038111) (lf 14967038111)) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630343) (lf 16845537300) (lf 1630343) (lf 1630343)) (node (lf 7047258153) (lf 134151425392676) (lf 7047258153) (lf 7047258153))) (node (node (lf 112711552835717) (lf 783712101566103580) (lf 112711552835717) (lf 112711552835717)) (node (lf 61027123585063) (lf 783713199668396062) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040730823) (lf 972867689868099620) (lf 16040730823) (lf 16040730823)) (node (lf 138554908639412) (lf 7305739405685070168100) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10182836929063844724740) (lf 1008901984982138926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 14362001448) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 1130533263338471512) (lf 123709622509721) (lf 123709622509721)) (lf 3449251)) (node (node (lf 101715094462601) (lf 9297933711458680799248) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 9298167919530025418806) (lf 2056363) (lf 2056363)) (node (lf 141302345441489) (lf 118756651761676) (lf 141302345441489) (lf 141302345441489)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 9298167898639304491024) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 882790748243132424) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 9003074034455920082956) (lf 1990819) (lf 1990819))) (node (node (lf 9740061023700435124228) (lf 734173610343907344) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 6346391615862070296604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637979273) (lf 738675561106538518) (lf 15637979273) (lf 15637979273)) (node (lf 130307900154029) (lf 108864805060676) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956871) (lf 918841536971112478) (lf 9731956871) (lf 9731956871)) (node (lf 1433773) (lf 7527082316872943042590) (lf 1433773) (lf 1433773)) (node (lf 15101206733) (lf 1130537658029604902) (lf 15101206733) (lf 15101206733)) (node (lf 7852597337) (lf 9076843009546522525732) (lf 7852597337) (lf 7852597337))) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 7896125292435443646508) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 140754334695542) (lf 2056395) (lf 2056395)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 10551960965571011592206) (lf 86871619387416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17248526521) (lf 16845471756) (lf 17248526521) (lf 17248526521)) (node (lf 15638241445) (lf 118757188632596) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 878287699444989976) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 6420241642551826022428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925323) (lf 13288128539) (lf 1925323) (lf 1925323)) (node (lf 131407344877742) (lf 135253889826896) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361882121) (lf 112163272884264) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 8265105202209998159902) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 936856485035114564) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436585126035516) (lf 1153056755678101542) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118208171532435) (lf 8264825971336519286800) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638497305) (lf 9297978763947629002798) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135030266232406172) (lf 130851011411976) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 94568200896536) (lf 1400995) (lf 1400995)) (node (lf 1459221259480481796) (lf 10403037198) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214782563847118569510) (lf 127553416003606) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 81000834017453136398098436) (lf 13087473688) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906218155) (lf 7896026204447548293148) (lf 15906218155) (lf 15906218155)) (node (lf 114912724033677) (lf 16509747227) (lf 114912724033677) (lf 114912724033677)) (node (lf 16309182643) (lf 135255903092846) (lf 16309182643) (lf 16309182643))) (node (node (lf 82814444134824463330082835) (lf 963864884028997667) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 819754091852234792) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1130533262130511942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249042656) (lf 8781695128555888640080) (lf 17249042656) (lf 17249042656))) (node (node (lf 48929945346057) (lf 8264852992934283558928) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834534455200006170) (lf 117659824472116) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12986944728738600517712) (lf 1153040260990173192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440941))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682161262724) (lf 7527091320773662916632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430036103) (lf 1130494775867523092) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 108862791794726) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046280383705464964) (lf 918841536836894748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328842320922066958) (lf 963857187447570462) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13624729743) (lf 1130534359360454692) (lf 13624729743) (lf 13624729743)) (node (lf 7986667575) (lf 8781478931584518651940) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 13087703092) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 1135030259721961512) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1130538760896692312) (lf 778333) (lf 778333)) (lf 3383707)) (node (node (lf 119307280490633) (lf 95667175669776) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 8265105227498765598796) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564909264) (lf 134149814779916) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 10478164998020038606860) (lf 6641530511643681980440) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516143) (lf 1044920334828765192) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 8559964868217642598414) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432583) (lf 878296495001272336) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174537) (lf 86871887822876) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638143113) (lf 1130537656955863062) (lf 15638143113) (lf 15638143113)) (node (lf 139104127393965) (lf 17181474884) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 963877533244899358) (lf 96217938911371) (lf 96217938911371)) (node (lf 11678351504) (lf 9297969747952281223198) (lf 11678351504) (lf 11678351504)) (node (lf 15101206673) (lf 1130512370469748792) (lf 15101206673) (lf 15101206673)) (node (lf 1693418338862825560) (lf 1153055656032239652) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 78074452492296) (lf 6510321741) (lf 6510321741)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 105014031999119) (lf 783709901133512728) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 882790748511567884) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 17181081620) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 774702701744513048) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 8264916049926136627228) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 16846028880) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 130856380121176) (lf 7315726417) (lf 7315726417))) (node (node (lf 1225023080250834952) (lf 138551552344104) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 819749693805658152) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1130531062973005892) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304224653533) (lf 8707908139066776682552) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118209782210711) (lf 6346382602065745772560) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511025036863824265240) (lf 9298077843139431333934) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338079) (lf 6125057697579801018376) (lf 6510338079) (lf 6510338079)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 24741763391493) (lf 6641611576436974796824) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 882790748645785614) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 17181098006) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 1135014318682636312) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906218149) (lf 8265060165114212745244) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132676) (lf 2097403) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566517) (lf 17181884534) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 1008905279020367912) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 140754334302278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 1153055659521900632) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846101) (lf 918813493921382416) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548443) (lf 9298167918430513791028) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315920) (lf 78074720927756) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 56628003282983) (lf 9297978751853001097240) (lf 56628003282983) (lf 56628003282983)) (node (lf 13356277897) (lf 1130517865612050452) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 135251071254566) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 963856087935901724) (lf 1171471) (lf 1171471)) (node (lf 11745452175) (lf 6641602572536254922782) (lf 11745452175) (lf 11745452175)) (node (lf 1071978771065159878) (lf 828753601303609382) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 135805928259798) (lf 7969876235535350530084) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339626117) (lf 1135007172595253302) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 7895990184446622285868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 1099005862830047336) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 972861642219094152) (lf 98965710602256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107741) (lf 138552827412566) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 6789140486433576091660) (lf 1925349) (lf 1925349)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 990878240020267148) (lf 8264843990133075312664) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564831) (lf 1130537656016338952) (lf 1564831) (lf 1564831)) (node (lf 7315693637) (lf 108861181181966) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 9663963152) (lf 10268778629) (lf 10268778629)) (node (lf 57728185999397) (lf 774704900767809564) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874094915720) (lf 16845668388) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1135037413930401964) (lf 134153707094086) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671480967) (lf 94568939094056) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 8264961087021922041886) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 1044936279022436408) (lf 15101206673) (lf 15101206673)) (node (lf 1693417238545760312) (lf 1153022670817132582) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118207768879251) (lf 684626310882066448) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7527082325669036064814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 9076473698983914684424) (lf 6241755165) (lf 6241755165)) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459918) (lf 10200875032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 1044920335097200652) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 9003056024455457079316) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 783709902542848024) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 7895990175650529263644) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 15570526312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 202317388120144) (lf 129757942218856) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 9731956873) (lf 819749701120606252) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 1008900880973791272) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1130537660042870852) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513899808129212) (lf 9003083065844430651448) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7896026205551489900690) (lf 9297861653864642740240) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 8265105211006091182126) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 1153011673687425032) (lf 15101321431) (lf 15101321431)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 7895990173451506008088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 1130531059349127182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 108862657576996) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 107212853018652) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 138548935098396) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1130504672546062372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554908754148) (lf 7969741127546529169444) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 29139004465171) (lf 11677491246) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 13690830888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348761) (lf 1130533262801600592) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326211) (lf 1153056760107286632) (lf 3326211) (lf 3326211))) (node (node (lf 10330573028832560971784) (lf 6641602564839673528336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056383) (lf 9298077847537477845046) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 91268860657676) (lf 141302345490641) (lf 141302345490641)) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 9298077831044803428376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143175) (lf 1130531059751780372) (lf 15638143175) (lf 15638143175)) (node (lf 8389501035) (lf 114361557975096) (lf 8389501035) (lf 8389501035))) (node (node (lf 25840603750411) (lf 89620801191966) (lf 25840603750411) (lf 25840603750411)) (node (lf 16040452263) (lf 7895981169550786134046) (lf 16040452263) (lf 16040452263)) (node (lf 1071978771065127054) (lf 1130512369261789222) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 135805122822326) (lf 9076689887159191650340) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 810731505810817156) (lf 13691805772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669491) (lf 7896017206044386557996) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 1130534364192292972) (lf 1810587) (lf 1810587)) (lf 3162383)) (node (node (lf 1269787) (lf 8264961079325340647440) (lf 1269787) (lf 1269787)) (node (lf 2072765) (lf 698136016694919176) (lf 2072765) (lf 2072765)) (node (lf 1925351) (lf 8560027917512914272268) (lf 1925351) (lf 1925351)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 1302683) (lf 123154966773776) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 738675560167014408) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 8560226075896518934540) (lf 1925315) (lf 1925315))) (node (node (lf 13745036271621) (lf 878285499884830736) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981531652258) (lf 9298122867041077215256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027366537) (lf 140754333892628) (lf 14027366537) (lf 14027366537)) (node (lf 68726792233005) (lf 134152767569976) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956875) (lf 783715955963707422) (lf 9731956875) (lf 9731956875)) (node (lf 131404458746023) (lf 7895990176750040891422) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448785) (lf 1130533259983028262) (lf 5436448785) (lf 5436448785)) (node (lf 7986815065) (lf 9076770951952484466724) (lf 7986815065) (lf 7986815065))) (node (node (lf 30238650343447) (lf 14362001443) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 7896026213243641315372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 1130538762775740532) (lf 1728715) (lf 1728715)) (lf 3457297))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 34636696838159) (lf 6641539518842936737816) (lf 34636696838159) (lf 34636696838159)) (node (lf 17248542905) (lf 1130484879725854732) (lf 17248542905) (lf 17248542905)) (node (lf 15906709733) (lf 17181032462) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 1008895936393117712) (lf 9597722763) (lf 9597722763)) (node (lf 10920940896786378424328) (lf 963856087935942684) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12175328511995280900106) (lf 13153894427) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 909359) (lf 129756331606096) (lf 909359) (lf 909359))) (node (node (lf 9346855575561) (lf 100066497314856) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 117658348077086) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130537659237564472) (lf 1761367) (lf 1761367)) (node (lf 1711436585663037532) (lf 9076843010646034153510) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118207768879239) (lf 7526956208386795044880) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772715033) (lf 100067235512366) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353229) (lf 118756383326216) (lf 16980353229) (lf 16980353229)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 6641602569237720039448) (lf 417827) (lf 417827)) (node (lf 1459221259950268482) (lf 1130538755796418572) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7986798663) (lf 101165136543766) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000833945388945089052676) (lf 918841536568459288) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532865973856010252) (lf 9297969746852769595420) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 16846274670) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 130857722298476) (lf 16443662515) (lf 16443662515))) (node (node (lf 936828446616682632) (lf 11544059948) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573461) (lf 963865983540641832) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 1130522267014070342) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014103650366) (lf 8560262136579375169606) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 13745439023113) (lf 6715326490739862650896) (lf 13745439023113) (lf 13745439023113)) (node (lf 516139) (lf 7896125296833490157620) (lf 516139) (lf 516139)) (node (lf 1826975) (lf 8560117987306438590472) (lf 1826975) (lf 1826975)) (lf 3309867))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 810742502000967812) (lf 7896017195049270280216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 738675560972320788) (lf 15503909063) (lf 15503909063)) (node (lf 860201) (lf 135250937036836) (lf 860201) (lf 860201))) (node (node (lf 112711552966797) (lf 878297595318222876) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 810734797835272222) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027382927) (lf 1044925283906158628) (lf 14027382927) (lf 14027382927)) (node (lf 2023543) (lf 7969822192339821985828) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 1135014320159031342) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34638441930791) (lf 15033172008) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 1130534362850115672) (lf 14564384921) (lf 14564384921)) (lf 3482023)) (node (node (lf 119307280507017) (lf 6641611572038928285712) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056347) (lf 117661435084876) (lf 2056347) (lf 2056347)) (node (lf 1013431976714764496) (lf 127552744914956) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 10478020865789331144716) (lf 5829873772398985314328) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 1130512367248523272) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1153051256375050252) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061028098481635332) (lf 711647910458277904) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31338833174565) (lf 6420178592157042720796) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638143185) (lf 1130494776001740822) (lf 15638143185) (lf 15638143185)) (node (lf 139104127590605) (lf 114362363281476) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745468561) (lf 98966650126366) (lf 11745468561) (lf 11745468561)) (node (lf 14027432081) (lf 140748629696550) (lf 14027432081) (lf 14027432081)) (node (lf 7852597305) (lf 1153049058962374692) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836371475) (lf 15033983072) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322663) (lf 8265060173910305767468) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 76974940848136) (lf 1663131) (lf 1663131)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 10551960982613777399830) (lf 7895918115857467949080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2105533) (lf 1130494775330652172) (lf 2105533) (lf 2105533)) (node (lf 16443613413) (lf 129752305074196) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 711652308504789016) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 13288824902) (lf 1663115) (lf 1663115)) (node (lf 7449976937) (lf 17181573200) (lf 7449976937) (lf 7449976937))) (node (node (lf 1224988445433233416) (lf 117660831105064) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 9298122870339612098590) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 972885282054144068) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088509751603462204) (lf 8560226100085774745656) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118209782145171) (lf 9297843639466133225488) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639465) (lf 112161863598126) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 134149546344456) (lf 1826911) (lf 1826911)) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 7895981166252251250712) (lf 1466531) (lf 1466531)) (node (lf 15369609413) (lf 16845488142) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 130851950936086) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720907) (lf 963853888912908312) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125901) (lf 8264961085922410414108) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 16510050422) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 17181818990) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 963877534184423468) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 918833285130780712) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 1130534361642156102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 9003074071839315427408) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846103) (lf 783705503087001616) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564861) (lf 123157382692916) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 8707908112678497615880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457325))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 100065759117336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027382981) (lf 828747553519894548) (lf 14027382981) (lf 14027382981)) (node (lf 15906726091) (lf 114360350015526) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582794) (lf 10469269532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328850567594852366) (lf 1008893184392364062) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681615) (lf 1130537657895387172) (lf 16040681615) (lf 16040681615)) (node (lf 7986667575) (lf 9002839860469435924516) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 12214362166) (lf 86321931657349) (lf 86321931657349)) (node (lf 30239992635415) (lf 6715398563727063498796) (lf 30239992635415) (lf 30239992635415)) (node (lf 761939) (lf 140754334449752) (lf 761939) (lf 761939)) (lf 3178761)) (node (node (lf 119309428007061) (lf 8264925050528321617936) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107765) (lf 9298122895628379537484) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214430691536) (lf 135249326424076) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 103914386137229) (lf 7526974227183351070744) (lf 103914386137229) (lf 103914386137229)) (node (lf 516127) (lf 1130531058946473992) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 90169483231246) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907719) (lf 878297594512916496) (lf 9731907719) (lf 9731907719)) (node (lf 57728185999399) (lf 7895918118056491204636) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874766020804) (lf 1107970730551590934) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1135037413930598604) (lf 114362497499206) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671480971) (lf 1008895937332641822) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 7527091324072197799966) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1130517868027969592) (lf 15101206733) (lf 15101206733)) (node (lf 1693418338862825528) (lf 1153056755543883812) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84023517546404981246148614) (lf 1008923977362178134) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 138550008840236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 81372987424776) (lf 8389402717) (lf 8389402717)) (lf 3375385))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 855771350710796430) (lf 810731499300388888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 1130512367516958732) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 7231862348601457147924) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 774708756306296856) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772016811) (lf 6715398554930970476572) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 14496235547) (lf 59928820162573) (lf 59928820162573)) (node (lf 202317522370664) (lf 134154915053656) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 79724190736521) (lf 783720904101576748) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 918828887084204072) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 1130533261996294212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513900345131228) (lf 9003056044246666379320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782145159) (lf 6420169578360718196752) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639157) (lf 117659421818926) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 6789140484234552836104) (lf 778327) (lf 778327)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 6715398552731947221016) (lf 55528357437477) (lf 55528357437477)) (node (lf 1468229559387742274) (lf 1130512367651176462) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16577847527) (lf 91270471270436) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 734173611149213724) (lf 112711552835723) (lf 112711552835723)) (node (lf 12684992653) (lf 9298077833243826683932) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 747687708499165220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852564533) (lf 6789149506826970382372) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 878300895061114926) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 12214255656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 1130522267685158992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 1153052362060709992) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846089) (lf 9664004112) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056381) (lf 112162400469046) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098192) (lf 6051198665889813790732) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408175))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 56628540203047) (lf 112160387203096) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335815) (lf 972862741596012564) (lf 14564335815) (lf 14564335815)) (node (lf 15772246187) (lf 17181229094) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204107) (lf 963877533110681628) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040452267) (lf 6715389548831227346974) (lf 16040452267) (lf 16040452267)) (node (lf 999913480043151502) (lf 1130504672680280102) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 135805928259766) (lf 7969885242734605287460) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6641530511650192507012) (lf 1135014320695902262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 8264925065921484406828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 1108013062084804712) (lf 1810643) (lf 1810643)) (lf 3178765)) (node (node (lf 972878684850667668) (lf 8264952072126085890064) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548469) (lf 138553498501216) (lf 1548469) (lf 1548469)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 990895282651873428) (lf 9297861658262689251352) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 1107970729612066824) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 114358739402766) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268844169) (lf 10939924496) (lf 10268844169) (lf 10268844169)) (node (lf 57727112224777) (lf 783712100156768284) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766020744) (lf 11141341222) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1135037413527748780) (lf 135253218738246) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11745222791) (lf 107213926793256) (lf 11745222791) (lf 11745222791)) (node (lf 16308936883) (lf 112160789856286) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1130531062167699512) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 8560262118987189125158) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301511) (lf 6346364587667236257808) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 98967723868206) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 90169080578056) (lf 8389369885) (lf 8389369885)) (lf 3473693))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 963853888912687128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 1130531059214909452) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1153051256911921172) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 878297595049787416) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068316684945203691532) (lf 8264925057125391384604) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947084) (lf 16846225512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 130857453863016) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026940559) (lf 878301994438541356) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 1135001672419213352) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1107993270875504708) (lf 122610110881991) (lf 122610110881991)) (node (lf 9335178535360133824700) (lf 1153055657374416952) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026202252887867526) (lf 711647908646338576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 9298122879135705120814) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843423) (lf 6789149491433807593480) (lf 1843423) (lf 1843423)) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 8264925054926368129048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 1130533258372415502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 114360215797796) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 774708756574732316) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 8265105201110486532124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 882795697320525860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513980596) (lf 8560036937906308562980) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004497941) (lf 13087653934) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 963882476215304232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401625) (lf 1130537660848177232) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 1153055660864077932) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 7527046280379342618640) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 117659958689846) (lf 1466539) (lf 1466539)) (node (lf 123709890961617) (lf 101164465455116) (lf 123709890961617) (lf 123709890961617)) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 117657945423896) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564253833) (lf 1130533258775068692) (lf 14564253833) (lf 14564253833)) (node (lf 8389501029) (lf 118759604551736) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961376916589078724614) (lf 107212987236382) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819226767) (lf 8264916051025648255006) (lf 12819226767) (lf 12819226767)) (node (lf 1071978770662473870) (lf 972868789379727398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1112522164304265398) (lf 1153030367264423972) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810733704834072708) (lf 963882483530252364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 8264952087519248678956) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 1130537662727225452) (lf 1827027) (lf 1827027)) (lf 3211535)) (node (node (lf 237595) (lf 112159850332176) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 698139315229851656) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 9002758782482003574796) (lf 1990887) (lf 1990887)) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 1269907) (lf 138548129792016) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 747682759421771784) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 8781587004781436207116) (lf 1925283) (lf 1925283))) (node (node (lf 22541666230281) (lf 702640711203520528) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 9298167903037351002136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143173) (lf 10403102742) (lf 15638143173) (lf 15638143173)) (node (lf 110016824868412175078228012) (lf 135252279214136) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 87420906365063) (lf 878297595452440606) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 8264925058224903012382) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 1071947981182058534) (lf 6510223377) (lf 6510223377)) (node (lf 7986815033) (lf 1153040262869221412) (lf 7986815033) (lf 7986815033))) (node (node (lf 47830836387863) (lf 14362001475) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 8264961094718503436332) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 140753864188020) (lf 2056403) (lf 2056403)) (lf 3522833))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 52228882882575) (lf 6715326495137909162008) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105535) (lf 9395462156) (lf 2105535) (lf 2105535)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 1135014318145765392) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 1008892084880736284) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 13154607172) (lf 1679563) (lf 1679563)) (node (lf 16040943791) (lf 130855843250256) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898509) (lf 107214597963816) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 123155906297886) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 140754334187576) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711436585663037500) (lf 1153049059096592422) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118209782161559) (lf 83572547584016) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655849) (lf 7896026214343152943150) (lf 3825655849) (lf 3825655849)) (node (lf 14832738461) (lf 127552476479496) (lf 14832738461) (lf 14832738461)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 6715389545532692463640) (lf 1351843) (lf 1351843)) (node (lf 1459208065340948484) (lf 140747891376140) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7986798631) (lf 108861718052886) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 10200834072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234469) (lf 7527091322972686172188) (lf 11611234469) (lf 11611234469)) (node (lf 121510062301381) (lf 16375832692) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577880275) (lf 135255768875116) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1008901980485435432) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1044943975603830854) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720439936224313406) (lf 9002983994349209714758) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48929945346069) (lf 7526983229984559317008) (lf 48929945346069) (lf 48929945346069)) (node (lf 516123) (lf 8265060178308352278580) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 8707691939896383438856) (lf 1843297) (lf 1843297)) (lf 3375405))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682631049378) (lf 8264952076524132401176) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430036103) (lf 1130493676355878932) (lf 14430036103) (lf 14430036103)) (node (lf 15638249700) (lf 17181212708) (lf 15638249700) (lf 15638249700))) (node (node (lf 6346382602072256233604) (lf 878301993364799516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142112669538808283150) (lf 918821190502776862) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040845521) (lf 1130533259848810532) (lf 16040845521) (lf 16040845521)) (node (lf 974935) (lf 8560118002699601379364) (lf 974935) (lf 974935))) (node (node (lf 86321931657363) (lf 878301994975412276) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 16912449576) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272217) (lf 1098997066737025112) (lf 15101272217) (lf 15101272217)) (lf 3514795)) (node (node (lf 119309428007063) (lf 6715398548333900709904) (lf 119309428007063) (lf 119309428007063)) (node (lf 9224227824150015983770) (lf 123158993305676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 129751768203276) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 10478164980977407000588) (lf 6346382606463792283672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516151) (lf 972862740790706184) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 82472901722126) (lf 1876069) (lf 1876069))) (node (node (lf 9740061028098951421958) (lf 878288798419763216) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 22542605918217) (lf 6715326497336932417564) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335753) (lf 972862741730230294) (lf 14564335753) (lf 14564335753)) (node (lf 139104127590573) (lf 129755526299716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671497359) (lf 13087522846) (lf 10671497359) (lf 10671497359)) (node (lf 1433745) (lf 7896017198347805163550) (lf 1433745) (lf 1433745)) (node (lf 1843409) (lf 140754334040102) (lf 1843409) (lf 1843409)) (node (lf 7852466233) (lf 1153051257985663012) (lf 7852466233) (lf 7852466233))) (node (node (lf 30238650327047) (lf 16912769148) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968320663) (lf 9298077842039919706156) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 8707493781512778776584) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162391))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 8264852997332330070040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2105529) (lf 828747552983023628) (lf 2105529) (lf 2105529)) (node (lf 15906676933) (lf 134150351650836) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 878288798956634136) (lf 13624500363) (lf 13624500363)) (node (lf 11611234443) (lf 94568469331996) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 16845946950) (lf 1679437) (lf 1679437)) (node (lf 7449976913) (lf 127557845188696) (lf 7449976913) (lf 7449976913))) (node (node (lf 1225023080250851340) (lf 123158389325864) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864357) (lf 9298167906335885885470) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1130522266879852612) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719085) (lf 8707800052675719594040) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488007) (lf 5829873768000938803216) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 7896125293534955274286) (lf 3825639449) (lf 3825639449)) (node (lf 6510338135) (lf 135249057988616) (lf 6510338135) (lf 6510338135)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 8264916047727113371672) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 738675560569667598) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 134150485868566) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 963877532842246168) (lf 112709673787531) (lf 112709673787531)) (node (lf 12684992677) (lf 112160655638556) (lf 12684992677) (lf 12684992677)) (node (lf 130306960629957) (lf 16846340214) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679221) (lf 135256305746036) (lf 7852679221) (lf 7852679221))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 12080021544) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 1130537660177088582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 1153051260938453072) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 810727101253877776) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 138550545711156) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 1153049057083326472) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506477))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 7896026202248525037592) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 1130504671472320532) (lf 14564253893) (lf 14564253893)) (node (lf 15906726059) (lf 118758396592166) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 10469531676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328850567594819598) (lf 1134993975837786142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966907023) (lf 140748495478820) (lf 14966907023) (lf 14966907023)) (node (lf 135805995245751) (lf 1153022670682914852) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339658901) (lf 963877534855512118) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 7527055302971760164908) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 1130533264412213352) (lf 778315) (lf 778315)) (lf 3211529)) (node (node (lf 119309428007049) (lf 9297942718657935556624) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 9298167931624653324364) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 17181016076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 121506572181645) (lf 85772107743256) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 1130533257969762312) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 91268994875406) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778631) (lf 878301992559493136) (lf 10268778631) (lf 10268778631)) (node (lf 57727112241161) (lf 8264852999531353325596) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882010476680) (lf 1130538756467507222) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1135037413930598572) (lf 118760544075846) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222795) (lf 1008913529518686238) (lf 11745222795) (lf 11745222795)) (node (lf 3691421747) (lf 100066161770526) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 972878684984377400) (lf 14027432081) (lf 14027432081)) (node (lf 1693418338862694456) (lf 8560118003799113007142) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 87421443301523) (lf 5756068777307456864272) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 8265105209906579554348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 82472499068936) (lf 6510321693) (lf 6510321693)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 999886538786652302) (lf 819738698689347608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 936833944040112140) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 7969732111551181389844) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 878296495538143256) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633859947400709554314) (lf 7527055294175667142684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 14496784472) (lf 59928551661581) (lf 59928551661581)) (node (lf 202317522370640) (lf 135254426697816) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9731956877) (lf 878297596391964716) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 11543085096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 1130534361507938372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445872513900345131196) (lf 1153049060304551992) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6715326495144419672198) (lf 6641530507245635469328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 123156980039726) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054815) (lf 8560027915313891016712) (lf 6376054815) (lf 6376054815)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 29140078338053) (lf 7527055291976643887128) (lf 29140078338053) (lf 29140078338053)) (node (lf 1468220762288046086) (lf 972862741193359374) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16040911047) (lf 101166076067876) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 878288799225069596) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906349229) (lf 117658213859356) (lf 15906349229) (lf 15906349229)) (node (lf 8707800064226900869260) (lf 1130494776941264932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664576181) (lf 7231871364596804927524) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 963870381587218472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1044949473161969744) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 9076897090125446414440) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028832560988180) (lf 1008885487810969616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564851) (lf 7896125297933001785398) (lf 1564851) (lf 1564851)) (node (lf 123710025179345) (lf 8707538819708075819020) (lf 123710025179345) (lf 123710025179345)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 7896125281440327368728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077639) (lf 1130522263658627092) (lf 15638077639) (lf 15638077639)) (node (lf 9224444023324234301610) (lf 107764488110136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17043571204103) (lf 1134996726765027356) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819226791) (lf 7527046288075924013086) (lf 12819226791) (lf 12819226791)) (node (lf 1071971074081079438) (lf 1130511269750145062) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 135805928128694) (lf 8560181053094384680996) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 702645114753925252) (lf 13691543628) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957927) (lf 7527082324569524437036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 1130538761970434152) (lf 1810635) (lf 1810635)) (lf 3195149)) (node (node (lf 972878684850667656) (lf 7527091316375616405520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548461) (lf 9298167937122211463254) (lf 1548461) (lf 1548461)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 990895282651873420) (lf 711652306692849688) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 1130538755527983112) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 118756785979406) (lf 7852564549) (lf 7852564549))) (node (node (lf 684626317392527492) (lf 9664225296) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999369) (lf 819740897712603164) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874766004360) (lf 16845684774) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1957999) (lf 17181491270) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 95668450738216) (lf 11745353871) (lf 11745353871)) (node (lf 12282388627) (lf 7896125284738862252062) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1130533261190987832) (lf 16309215443) (lf 16309215443)) (node (lf 2056435) (lf 9076770953051996094502) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 6420151563962208682000) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813353) (lf 7896017207143898185774) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 91268592222216) (lf 15101305037) (lf 15101305037)) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 1008889885857480728) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1130533258238197772) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1153055654958497812) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888517) (lf 819738699561877528) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059428) (lf 7527082315773431414812) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939107644646129676) (lf 15838961772) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852679219) (lf 134155988795496) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 918828892922937388) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 810743593928343592) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804653084887) (lf 1130538759554515012) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640652382) (lf 1153056756886061112) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7896026205551489900678) (lf 6346391609265000529936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 9298167915131978907694) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 8560036922513145774088) (lf 15101321375) (lf 15101321375)) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 9297942723055982067736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1761479) (lf 1098963530759962638) (lf 1761479) (lf 1761479)) (node (lf 15503777959) (lf 118758262374436) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 878296495806578716) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 14027415751) (lf 891802896575283236) (lf 14027415751) (lf 14027415751)) (node (lf 138554908754100) (lf 8707610890496253411364) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 29139004465157) (lf 963865983540641827) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 1008918473160097832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288921) (lf 1130538760359821392) (lf 6510288921) (lf 6510288921)) (node (lf 3375365) (lf 1153056760509939822) (lf 3375365) (lf 3375365))) (node (node (lf 101715094462613) (lf 94567664025616) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 123157516910646) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 107761535320076) (lf 141302345474265) (lf 141302345474265)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 123155503644696) (lf 127005875364007) (lf 127005875364007)) (node (lf 15637995657) (lf 1130534358286712852) (lf 15637995657) (lf 15637995657)) (node (lf 8389501005) (lf 127555697705016) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 774708756708950046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16040452239) (lf 9297933719155262193694) (lf 16040452239) (lf 16040452239)) (node (lf 1712209) (lf 1130522264866586662) (lf 1712209) (lf 1712209)) (node (lf 7986913385) (lf 8560262117887677497380) (lf 7986913385) (lf 7986913385))) (node (node (lf 810733705035423876) (lf 1008918473160097859) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101717107859607) (lf 9297969755648862617644) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 140754334613612) (lf 1827019) (lf 1827019)) (lf 3244303)) (node (node (lf 253979) (lf 8265060158517142978576) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 698140414741495816) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 8560117989505461846028) (lf 1892547) (lf 1892547)) (lf 3293509))))) (node (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 1269899) (lf 8265105194513416765456) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 828747552714588168) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1153035863212032012) (lf 1990851) (lf 1990851))) (node (node (lf 9739988966106397196292) (lf 878287698908119056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 711654505716105244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564237449) (lf 16845553686) (lf 14564237449) (lf 14564237449)) (node (lf 139104127639725) (lf 17181376568) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96216999387271) (lf 918821190502998046) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 9297942726354516951070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712333) (lf 1130534359494672422) (lf 1712333) (lf 1712333)) (node (lf 7986683961) (lf 8707908128071660404772) (lf 7986683961) (lf 7986683961))) (node (node (lf 47832447000599) (lf 14362894422) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 112161729380396) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 140754334679156) (lf 1728667) (lf 1728667)) (lf 3490067))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 7526983234382605828120) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548473) (lf 10403020812) (lf 1548473) (lf 1548473)) (node (lf 15638241477) (lf 114359142055956) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 734172511369134104) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 1134992876326158364) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 16845930564) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 134154378182736) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 112161125400616) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 138549069316126) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 1130512371275055172) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711436585662906428) (lf 1153055656166457382) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100615985488019) (lf 7895891089861657165840) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 8264961095818015064110) (lf 3825655833) (lf 3825655833)) (node (lf 16980353181) (lf 129751499767816) (lf 16980353181) (lf 16980353181)) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 7527046284777389129752) (lf 1368227) (lf 1368227)) (node (lf 11953940561512599404548) (lf 698139315632504846) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 114359276273686) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136398098442) (lf 10201096216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234445) (lf 100066027552796) (lf 11611234445) (lf 11611234445)) (node (lf 130306155323589) (lf 16846323828) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880243) (lf 17181802604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1135002771930857512) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1130531063107223622) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050849) (lf 8707908152260916215888) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759301641) (lf 86871082516496) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 9298077846437966217268) (lf 417835) (lf 417835)) (node (lf 53332555800657) (lf 1153022668803866632) (lf 53332555800657) (lf 53332555800657)) (lf 3391789))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 1026915284114751620) (lf 9297969744653746339864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503909063) (lf 747682760227078164) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 101166210285606) (lf 7449976939) (lf 7449976939))) (node (node (lf 7526974222789667537028) (lf 918823944650850332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328850567594852390) (lf 10603528222) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040730767) (lf 1071946881670430756) (lf 16040730767) (lf 16040730767)) (node (lf 974903) (lf 8707691955289546227748) (lf 974903) (lf 974903))) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 1008923970718318632) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687640) (lf 1130537661385048152) (lf 123159866687640) (lf 123159866687640)) (lf 3547567)) (node (node (lf 101715094446217) (lf 7527055287578597376016) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 138552156323916) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 130851279847436) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606868) (lf 6420169582758764707864) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 1130522262853320712) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 6789077437138304417806) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740061028098951421956) (lf 107212047712272) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727112241189) (lf 7526983236581629083676) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077577) (lf 1044920335768289302) (lf 15638077577) (lf 15638077577)) (node (lf 130307497500845) (lf 135253084520516) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745239183) (lf 963857187447529502) (lf 11745239183) (lf 11745239183)) (node (lf 1417361) (lf 8264952079822667284510) (lf 1417361) (lf 1417361)) (node (lf 1712273) (lf 882806692436803640) (lf 1712273) (lf 1712273)) (node (lf 7047159865) (lf 1153052357497307172) (lf 7047159865) (lf 7047159865))) (node (node (lf 47830836371463) (lf 16912449603) (lf 47830836371463) (lf 47830836371463)) (node (lf 7010591510958326464662) (lf 117659287601196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 5534662808028219293704) (lf 1810525) (lf 1810525)) (lf 3211543))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 86441664369572064459407374) (lf 9297870665461944008728) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750240579768) (lf 1130504670935449612) (lf 140750240579768) (lf 140750240579768)) (node (lf 15906676901) (lf 135249863294996) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 107212584583192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7895981168451274506268) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 13959913552) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944145) (lf 129756868477016) (lf 7449944145) (lf 7449944145))) (node (node (lf 1225023080250851336) (lf 138549404860456) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864341) (lf 783720896249823272) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 1044942876092203076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224719069) (lf 8781587028970692018232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118208171532423) (lf 702640709391581200) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825541145) (lf 8265060175009817395246) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 17180983304) (lf 794719) (lf 794719)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 9297933715856727310360) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878448541828) (lf 828747553117241358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 135249997512726) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 1008913529116033048) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611185293) (lf 7896125283639350624284) (lf 11611185293) (lf 11611185293)) (node (lf 130305886822541) (lf 2097307) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415221) (lf 17181868148) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 963869282075574312) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 1130538759688732742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 1153051261475323992) (lf 3195139) (lf 3195139))) (node (node (lf 48929945329673) (lf 819734300642836496) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548459) (lf 8265105214304626065460) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1153055654153191432) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522861))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 8264961083723387158552) (lf 30239724216359) (lf 30239724216359)) (node (lf 15637995717) (lf 1130512368053829652) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 127554489745446) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980976582788) (lf 13087506460) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745452199) (lf 6420241643651337650206) (lf 11745452199) (lf 11745452199)) (node (lf 16040648847) (lf 140754334023716) (lf 16040648847) (lf 16040648847)) (node (lf 135805189939383) (lf 7305793448880598712356) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516071190661) (lf 1008913531129298998) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 95669054717996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765570287955020955674) (lf 1071984265065775208) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 7527082309176361648144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 123159664394326) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 6125057699778824273932) (lf 1892581) (lf 1892581)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 846763051944411276) (lf 7895909108658213191704) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564847) (lf 1098963530357309448) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 101164599672846) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432581) (lf 918841536031588368) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 9297870667660967264284) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476048404616) (lf 11007123492) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1067481769849749676) (lf 127556637229126) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911367) (lf 1135014319085289502) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 7896026205547059920926) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 1130522266074546232) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693418338057388088) (lf 8707691956389057855526) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 100615582834835) (lf 5829855753602429288464) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 9298167914032467279916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 9002686722688942260232) (lf 8389369933) (lf 8389369933)) (lf 3375389))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459926) (lf 918817891967893528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 972862741059141644) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8560027921910960783380) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 783709901133471768) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 95667980976156) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 16846094424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 202317522337872) (lf 17181638744) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 114908697059469) (lf 810742501865848876) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 963864884028997672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 1098986071620747332) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345000124) (lf 1153051259327840312) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7895918115861830975622) (lf 85771570872336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 138550143057966) (lf 12416639129) (lf 12416639129)) (node (lf 778271) (lf 8707601867903835865096) (lf 778271) (lf 778271)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 95667712540696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1468229558381068294) (lf 1044920335231418382) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040911015) (lf 107763145932836) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 89620666974236) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218125) (lf 123155772080156) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132620) (lf 828752501791981604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664461493) (lf 7305658340891777351716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 918829992434565166) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1008906378532012072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288983) (lf 1130531063778312272) (lf 6510288983) (lf 6510288983)) (node (lf 3293443) (lf 1153055660595642472) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560988168) (lf 6420241635954756255760) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564843) (lf 8265060179407863906358) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 90169349013516) (lf 141302345490649) (lf 141302345490649)) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 8265060162915189489688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027382921) (lf 1044920335634071572) (lf 14027382921) (lf 14027382921)) (node (lf 1941613) (lf 108863999754296) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 1135014318951071772) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 94568603549726) (lf 11745419407) (lf 11745419407)) (node (lf 1071978771065159822) (lf 891803996086911014) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1112522164304265398) (lf 9002902910864219226148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810733705035423890) (lf 13690830915) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107957911) (lf 98967589650476) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 140754334580840) (lf 2056413) (lf 2056413)) (lf 3326221)) (node (node (lf 972878684850651272) (lf 100065222246416) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548445) (lf 698134917183275016) (lf 1548445) (lf 1548445)) (node (lf 1876131) (lf 7969732107153134878732) (lf 1876131) (lf 1876131)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 8117414155484147122316) (lf 6346391613663047041048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 140747891343368) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 127552879132686) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 13087408144) (lf 1138699) (lf 1138699)) (node (lf 10920940896786378440740) (lf 918820090991149084) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1663051) (lf 12349300792) (lf 1663051) (lf 1663051)) (node (lf 909419) (lf 118761215164496) (lf 909419) (lf 909419))) (node (node (lf 6420178585566483398790) (lf 107214061027368) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 8265060166213724373022) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1071957876786708536) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 1153040263003439142) (lf 2056427) (lf 2056427))) (node (node (lf 118208171548823) (lf 6641512492847125954576) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 8264952088618760306734) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980386013) (lf 101164197019656) (lf 16980386013) (lf 16980386013)) (lf 3522845))) (node (node (node (lf 78582687194285503361908741) (lf 3228003) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 319523) (lf 1134990677302902808) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1130537656284774412) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 90170020102166) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932933) (lf 878301993096364056) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068532857727317475340) (lf 98966515908636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323595) (lf 16846258284) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577896691) (lf 135255500439656) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026940557) (lf 918841537910636588) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 918829986595848232) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 140754334285892) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652350) (lf 8560226106682844512324) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7896026205551422750854) (lf 6420178585559972954128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 8264961099116549947444) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 8707610875103090622472) (lf 1827031) (lf 1827031)) (lf 3375401))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499013) (lf 7527082313574408159256) (lf 99517413499013) (lf 99517413499013)) (node (lf 1892551) (lf 10403086356) (lf 1892551) (lf 1892551)) (node (lf 1908841) (lf 127554355527716) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 783715955829489692) (lf 112710479093893) (lf 112710479093893)) (node (lf 25841409253391) (lf 774706000279437342) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027415695) (lf 1130512369127571492) (lf 14027415695) (lf 14027415695)) (node (lf 134706416615604) (lf 1153012775078117412) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10182836931263069331474) (lf 963877534318641198) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1499191) (lf 1135019264605519912) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1044953871208480856) (lf 15101272279) (lf 15101272279)) (node (lf 3416479) (lf 1153056760912593012) (lf 3416479) (lf 3416479))) (node (node (lf 119307280507029) (lf 8264916043329066860560) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056371) (lf 8265105215404137693238) (lf 2056371) (lf 2056371)) (node (lf 141302345474257) (lf 114358605185036) (lf 141302345474257) (lf 141302345474257)) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 138548666662936) (lf 127005875298439) (lf 127005875298439)) (node (lf 14564335813) (lf 1130537656821645332) (lf 14564335813) (lf 14564335813)) (node (lf 8389500973) (lf 129754720993336) (lf 8389500973) (lf 8389500973))) (node (node (lf 87420906365067) (lf 774706001822973982) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 7527055295275178770462) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 1044926383417786406) (lf 6510223437) (lf 6510223437)) (node (lf 7986913369) (lf 8781623046772594769956) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237015) (lf 1135019267223158860) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 7527091331768779194412) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 1130537662861443182) (lf 2056415) (lf 2056415)) (lf 3375377)) (node (node (lf 221203) (lf 9298077826646756917264) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 10402988040) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 8707691942095406694412) (lf 1892515) (lf 1892515)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p31701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd340bc509190561eea3a6c74d0fe9423e3298869211b1804354453f85ae133c07445398a7e14e42c6508b85a6084c82e50898d2a421e30086d88aa310c430e84488a9f153c2bd8550a10b11742b3476f81160e5e415876e872b0e541ea8396a107010409986f88efb215c3be5081801e002c0da507f801606da424c23f052209d4811808a8f2321243c8435d8a223ff21acc35d079a0d6283ec1fd0b5e104c3a08f69045541ee2df845d0a9141e62dc85e29f8b01f47e250778b76179a83ac041013a005407441bd837a38940e78e7a837b07340e98e28837306f400b81b8a0e741cc83a8e5f052e39f283ac29b053a3952839cda51b3e0a646cd50719d9e39941988e30a0df09140258262a0db129427946e1829605ca36ec6e10be61b7234dc01d01a23e0234cc69b0be21a62835c5e5091a179a834c597017639a434190678582419643787cb90a21f2a055c4f909e202ac08f47cf8fe61f3a831c2a705d5418631a826aa0bf19a4354505d8146039282dc113004d416620d838ea0af052c0db50558bde3cbe2f886a89e573cac79786ab1e59414e2bf84f29ef33de4175505181762b42827c62d1f5d096611e803505720962826c14b02f1412e051811e8df3028c07446f58dea17ec37c4f9384063e4c2c642898cb60a22440c571110141262dd85e3110315d427845eb8872167422745e98bd615c42f447ef91020f243f987eea08f0dcc822c87b0fc3217c3f05043887218c42274239883e08e2820c6f30de20e342a5503f8702152a10ec201043940f620b86a8a07716f42f150398146039a81bc2070402039a81ac33b02e540ce12482ad004d40c660b86ff1819405602e901486cf0d9c13b48018ed61d363a6880108ad40be00c860aa05b191c22bc43308ad40ae219806908b140a618b83e4a04f01440ba5025848e195c30550239ef61daa810c1530a72148280fc65700de0a1280ec06b1ff5406e4f886d11409406604487af8f5e405e432876ca02b10cc22b808920272004431876aa023348c1958c7e8d8b182c38e86c50b19403e325866490bb1b0c36c47618ec22172223c431088d114e2198452a01b218c400500b8af2162c2695009847a0962803c07d09e51f9638e87e4a00b332c65a87031971400e2188613088d400625284d29fff1cb431586d89ffb16ec2f147e58d8216323dbc7b710c61f927fdc2ab0152047a077c14b02e903ae075800d01dd3df620e8f7c9ff307f4205818304553fde372873c9cd30fbc3418728846f080c11b4e1f8b2e19f47b847398a663ef43d2417d8b461ce20bbc177001e05f23a8c76d0e9f00243a8874e8983029c26080e89c3b173c70cc7431c1b3d9c416479590be1e5202ac05900b6017402b80551c1a38647228e6905ee091c7918e971c3a196c74d87051cee0df41404e1d9e463a5c1238ff5051239dc1c687051d35385630a82589c1b04a402c80571c2a391c2718e0c9c2b04a402d805700aa385470d8e6b05ee19747918fd51fea3a841c68e790e0a3aa270ac05b00ae015470a865d08e63fd47fb84e31e46387470f4ff78cba3fd423982f71fee387670e870f1c2d3fd61238ff49fef0bdc23a8e1e9feb0df41434ff38ca20a1a791c2470ca20a1217fc0a905fe047a78ec31f07c93c6e78e8f1b0e0e3c8a78ec70f0e0a3c727f8c31707213fbe0a581ba9c2b138c70a4fed8872141c22747fd90561ff27f5c8650f5d3fa60a683e49fcf013c1a881788f6b150437b475b8eb61ed2057c207015d3f6e17a82ef07c93f462ce84a51fa11d9e3d585cf0ece20e23d0cfdb0f413f9632d82869fc7091c1444fe182a206d27efc14b03693f7628985e28f3b16843ce4fdb90ee20b27ecc6010db53f5e7e085ce8473170c101811d04713eee1008fba9fab091c32e82889fa716747e8c51309a53ee61008fb89f9f1fec3c5c8490f15211e42b88469f9b1afc36c4fcb8b3a134a7e4c71b0e713f1e43287f69f8b1974143481790ee205a7e1c799105d1f1e43587c69f833db44174fbf902e21dc433481d906e20727dec76110353ece1008fb29f7716947dcc3f704393ede3fe882b0f653ed62d184d89ecb16947b24fb38b4e101410e4fb18da20fac3934faf8cd21a5243ac84f0d691f5e43a88770fad3eb62f786f29f573eac384870b1cf53eae73e870d1d593af67418eb30e1e3af27d4c3ab1f4f093c72a4fa58eca21c2434c6530de51da643a86630ed2212c35b475f90d219fc3af884d0d71213e43a887710951d8e3b1884e9f170fb47c54fa39ece219a7d0cf6d1f2f0fa47cb4f9f87b60c1a7cec0df04393e6e124824b07c93e6638d84030d221cea7cbc59b0da21c9a7cac7630f0604b23ccc86b0f313e4e0a982368fb321ac3ec4f91887a10fc2c64f8f9ede1ae27c6c67f05813e2e2cd867f0e513e2618b8f8785560fec1f24f8583f6166c1074f8387fa05b410d4f81843a08641fe81789eff166c3934f7d8406067411b4f7b90c61eda41dc74d107617b27bcc74310fa1f5642887d49eef0bac42587d190ee1f427bac14b004d3dce10182389ee31ad43948f6f909a3db643588689ed721dc3d04f6990fe1ea641b87a89ecf21dc43a4f658402038c3cec40104391d963b2879c9ec707ec05b8211025a3d863cc886b0f01174e30085f1080a169c10d873b02da1b7a10dc201043517462e985690ba1) (ReplayFast.packedGroup 6 0x38ca6fad0e71be938d603681e1106e37dc05080fb044206dc82b8145225a38d26fcc06d106e37e405080fb044206dc82b81451c6e44b60198758a243398c8908e6086ef0ddc0dd406580ca426a895c42d1cc9439e21880a120d200dc87387f4a253105c21750e78ef21d2c07d814521cd3bbe2438eeea24f3bdc89084f4a24b196486e4f03a01a40b2780c59d09a13bfe3828f030e163c0435f8fe50d5e3bfa891cef31db237dc03080a1024a40b484e880506be1df40dc822101f541a601b9068a2431afc7f247538ea603f288fc57d0bcd447618b8354a2370fdc10d5119883a08ca887c31902a91d4e3be8752a12f425c22d474d806e41a431c874ca03f0be480f510b81421d3a879c62d220143c672f870f1ca9434e7718efd05263b62865c4a7015d08d62e18234a12712c422350919c2604946eb508ba1224282834c4b120053e367c6902ca083052c43b50358af6160c2794ff78196009a7d5c41d1f3b16f47b94f8d90121ef413a4f8185f23d8e32b82849d7b16ec8364e158f16002243bc1b703761074435c5c31ee521967c890f290c7196c820484980b6212242fc2011f01215e1f68f6290a3194c878484580d2432a421c3ef20d1174e38f85d290830fbc7c6483f9f563af241bc041221d20d6035910a905707ac84948298c461992413c1352115208e03490d29043053481a423d847a385240ac5b31fed083e0fd820e844f07f4113422d83fa08b23f9c5a51f39097611e825c84af08f412b425b847a096a108c1fb0421082e0fd820a841b07ec10644438862110a222c431088908be0fe822e845707f4115422983fa08a213cc23f04f109d611f827488b710cc22d47ab8fe61eaa3cfc7f30f3d1e163f987848fd320dc3f44149906e0522409c83710691fc641b88148eb31fc43ac47778fe21dda3b8c7f10ee11d5e4158756900f20ac403481190a2204a3e0c8510f811e0e42887828c93217c32447db90be1f6a3e1c86b0f851d564358754901b21ac40847eb90ee1faa3eec8770fb91e1e42b87868eeb21943ba474b90c61d2a324c8450c9117b642185ec901721042f647ed907e17b22b7c8290add1fae410856e8fd3209c2b747c3904615ba251c80d09451e1e40584a287931fb41e4475d8fd60f223aac7e907910aa63e182a882931e1c0a4403f8eba00fa004c75500111d4e3a980088e971d2c00447578eae00223acc75900114226396862b2111445e3008694a177018c85d509583d64252850c069214141861229060a03f091c80f42598c360962810c43f204140b6034902c82fb1c6c0be42ff80ea0bfa3cec2010f3905561028154856b092415a4285848e0a12141c2470505085e10082168433080410c421f8402087a135c24504d509a6122826884cb09141324267848a099a140c2470501113e21c844e8ceb1c7c33a47378e361cda39ac71b0e691cce38d87328643092c1904521887e1482131c24504c508d610182348477080c11d4233840608ca39dc71b0e753dfe1f88f7e871b01e41c64ff580f23fd285cc2492171430603a90c09fab01f47ea4f998b463e6288ac3db07ae0e42889c0270bfa0a12888c195004d443e09e809ca21b03fc013510b82720272884c03b08913e2600e80e4860715c42ba84f28603106c7c4428780de091c80f865706020c0c1435107864605e2882c06f21591ef63f887bca1370a4c84d5103814203ea143c28706eb0dd41f25101894a135a7f2c6530de138762d78e1c871b091c1c68fe4a1ff160c2a950fd85ba03f287dc24706fe196c14150f98b8643de25284f0a1eb091c143828506ea3f6a34dc5a50d3542b612390ac889310c4309844888b310cc22c50f38fca16340a98520a1e3423437850ef8862112213bc23f04ed426e11f863b213542e633690b8a1db0ffc1f248018c722002144c079048e0e3414450eb8c72115a7e2c2471f8943a601681cf0115209608a802688b314ac22c481b8a5e15bc40d885f10493f161be8fc4a15b196c85644f9a02e022a276c4ed0b19001e00380fc89eb13d42be84f8a1cf08840db477990c61de2872c4a50a71438e04f80fc8fcf21dc3f383c8a1c3051c0e2803b02c1437e2fc8664a1bb1afc37850dba19242ea86cd0d5010d432e29590caa1af188c04650d58ee21fc4404845588661152865c4330522191c86590d386ca428284ec069213a4282868c2471f893fce1238ff2a19f010c04e408f80d2023a84ed09d0f794336312900ea197424422c50c981fa1df440250c78c4a43163268664a15f160c2be85488fef1fdc4328069215d1e36431878ca1370d9413b434785e20f9219dc34706760f92047d09b2122023a84fc05d213e022a861c4a509ed023e11f808ea1830bdc79150bf8bfa17fc0135091a122201a85ec01d001e039285dc63f08ad42e617882c901520ad285bc05d21350e2e1c2838b07c920f6432883d0bd942d61238286a167405c04350b1869a1b7a857c8032059191684f808686cf08fc02d808f8c8a0d9a046c6690d2d00060468001011d42b61bf8286a15710c401884489fdf07747f75087a10e1a4a854c7990f45429e15983e4a02f405c3fb50a580621542851c6510cc9428611f864704ed3fd63288ff4a13f1dc484ec7f1101240b284dc4330c8614a422c509985f23c8a169c2d3058e0f9284bcfc71005425600580172127)) (q (ReplayFast.packedGroup 6 0x1f2416151f98c5e09928fbc4bb0ada172219ac24f057a0f1c19a51e58cc647927b7cf6f0d6547d6351873ea3e7055c2aa81f6a3e30fdc21751ef854e219c43787d10f961d8c17382bd051e1aca8f6c6530d5147ae13291e98c6618bc39d51e781b63eea8f2c0851b99478e15382c0a3c310147e451df8b2e39a28eec4a509a11f263ed87c8a3b71f1c3ec91da87830f0419b51db85820f1c19b51d984f641628dec5b32379475e1c78391034a21428eac81d0a65467e43a86b50ada467c42651d38d46387a8e8cf67230716bc8c151cf8d461d0a8e6c31706ad472e371817f072946062db9182896f460425b51c98cc61c5a8e3c67d096d08be20585b503221ba411783730fc21e928e2c6570505470e2d0821aa38320f440151bf8dce1d048c58712a37b1b943a051bb8cc61ae28dccfb30b4e0b5c7e451b782da0d5a8dac7630d6d46ce06c8fb2a3631b2c1ab51af84de0dc28d6c3150dce09bc1b887e110f6460a8d5c5110bd146a62889076a34f198c38951a58d4621d28d1c4690346153a3f1c7d50fc5468643888130b9121d643a8742a33f203425d519d8b7a3df23aec31504de1d748cdc7d505cd462637583152311042e20f810aa333155c2e8519788261d047b4822ca32b056c107519390f246467b68fb09ebb1b9c7ae518f9f461c9a8c6c71523171d8443d51898fde1d128c3c5a1223546163758740a307103437387408217042c7ce481d903a21fa8c0c7f110e145fe3198264a2fb21bc40884baa2f718ac36d86010d2545e60278262a2ef05fc3718392a2eb18a413251738b423ee28b8c5a1043945be20a83b7085d45b63c187a6a2d7106c1ba8306a2d3016c323808b2026116a8b3c1db20ad45960228266a2c7052c0ef9161809205e28afc03d225a3edc2a8515d8ae621927bac0731ee9456e3238274a1db1b7c36c831721d945660a68320860b01d418244db8c2a00bc3b6876b1fd63dec11e825b09b60f9c153915880ab022c02a8000a2b318ec02d84db04ee0c5420482eb0faa1d728a4c5032291455e01881d309f313e42a84449805a43a480b84489beb01d46fa51558c52403a8a9c6010dbd45463f387c50581453e01690eea29b012c133514b884a0f928a4c7f7088d44ce02791329c6f188471b51478b823dca8a2c00b04d1450e3618320a283013c319835104d144fe40c852ea27b18d4029844ea2770ad41f251398062022a893c6010be21b7a29dc2f7224d14de29d85370b1944de0e98000a26b014c18044ed89d213b2899c62922630d24134512d865a44b2897c621088d408e320802b0246408a896c61f04b5424e3109092a2570c5c1c9512782760c42892c14b046d448e3208274a2433c0c3b5510d8c82016c093902385c602248118274a20b01e41805103a20643d42f7826904ce0ce41628fdb07ca0dec1405103859a0d1413150f18cba0a1251ac2c507c91ede02b90bb2026021a3b9c74b0ee603121b2c36514690ec63db83b0a1cf00ec195825aa1a718cc134509b8bde099a848c19902a93f8e022806f06013bfe31482669dfb15ec2f14efb807a1884877832b0ffe1d6c12d4ef984ae3bde78187ac9deb18848048fb721dd0c063288629216a0a14134830104cd3bce31a82689de318d41334eefa03e13d2771c2cf04cd3b8603681e101393b6602282629daf00ec21881471c2a438276acfeb0742096a730c06f013939662df85489caf170c11b4e3f82da0ff42d2821a9c6f00f4883825a89b718ec14a827489ab13542ba84da888b00ec2224e35a0021294719c57109e10c1618286571fc537e60a5910d20ad37d61828f6288b3019c22c4145828a384a165c2cb0cdb19b46fb4def8b9a1f0c4174643862e0d4a214c65b050905160a28e5b085237bc8828e630c86124472e86ff1cc237ce31290a28c87018c8828e630c86115c4018fc700de397c6f98e5d090e07b472b9069106e375a6f7c42908a2051472a8def0922397438687071c6537be72a8e5f0e0a1c2c7318e351cc1337e2c0858b09e510a60a28df51bf237bc66e8cdf1c6e3bec27a8429050d38de77087050e163be477b8e358cb64372338c6711bef029415a4df59bea37dc72c4df99bf23bd42488ef29bf311ec23e8efc9be737cc72f4df788fa397a6fac1450cbe37ce8788703220a398a6f7c47b1cb9374e20c886a8883192c41441459c2605142488e5d2256051423e84411caa1c3471944418e0e1bfc77590cd09e905160a284411ca6397c81688090f7a018c71f909b225639523a6c4af20051106220847b1cb111066e98e5c828b374c72d806d1c6e20dc8488df500c637cc0a28edb0e9a37ba0a2c44100c6396c219806d106e424411f8647205a200c40288091f8e1df43de8df9028a184c07d800321dd37ce6f98ed9090e3b526f9c06308a210cc0368837047e191c8168803100a20243be87bd1bf237dc2438df3028a440a6fbd1231c6a434a6facdf51dae11ec76c4df59dc638dc036823f00c237dc23d8df51de937de030823f1dfa439c6fb4ee39dc611ec7774ee39de611c47784e3783c6078477e8eff1dc5374e71b8dd30aaa11042498e5f0e121c0c73191251cc138de2288e5f0e061c24719d12109e9374e72b84711dea1c0c38491271df105167e38061047e08840db81b920ae05141af827901f21d3c7198df30076374a719d0690066) (ReplayFast.packedGroup 6 0x16046948cd388f213ca601ccd3180630141458c069a1743c4231858b0b02401c9438d0aa00f162c1e885790c5e33dc168804b24ee014c26990de9a17162c2c08cff25364aac2c0858b200e33fa62fc201040e317a676cced051a342a946c62318c5437e34c842d0e6d318e86f8c62a50f11e4943517b8b02162c94d84f699ff33fc8bd8c10a51701240a14c4d98ae0a6c6264c89991e0a6c644528988c62ffa878c46317fe43c4906c42d199d43c62458cf1993e0a7465c4cd7a1e24832669ccd7052e0a446694cd799e20a3466b52799a320a6c66b4d29853a34a267fd27919fe0a346715279852a0a6c669520d9a320a54678517b980a0a3c60150f1853a0a4467f500585320a746014d2998220a5c6714ce1834a07ca66ec20704060bdc08f4cdb83b60272662c441060d317e16b80e48d0f18bc16c826688c71a1c2318cab1935118e2318c9f0516317a633cc6705320a4c6694c6799ae0a3c678468788c6327c65c829918bd118e23181ed0d0e319c85690051957188c8514c67995611f46334cab98ce123c944468780d601bc038868718cf33ec62fc7fd192d1a1e2c0858b088213ea231c7fd08c608141018c8500da06dc0da838106fa325c3438cfa8ffb011467b46878b02161c23e84910a91118e66e8029008e0114020804308c6319c15b86890d0e309c64b8ca50c42338465784b118be09743d987fd225d317e62f8323066245ec6624c6799ba01040218045008e33842c5857909a61a641e883dd184e325c6528c5f195e12c4667872d06b64a84662446399ba118c2c580470af201040218ce109a610b49594c638c461a5a231ccdd0016010c02285810af20c3c231842d061241ac1428c9718c6124467d4c6398be32ac65a8477038a32bc4d2850514f9118e1878cdd00860114005820704060c2408f8c6308ee11f487884632569318e1018207023e318c2468cde98c716042c58d2918ce318c2478cda9a53080c2c08207023e162c80f84fa99c3123423b8cab8b02161c0bf854b1956338465a4cdd82fe162c2bc8cdd19ee20d49068837013a34a493c928b09a64a3434b830b0cca34a41428cfb192d4a36102820725194a2e2c085870912121c94584710a96091c95accfb02894ace1e885790d321a5c3158736a4f3081410386030c0a009a906c071106a337466f4cfb99360a3c65c4cdd82823372670d2b318bd337604e848d091e11dc037927918ce33dc631c5870b0205fc2a58c6319ba4acc670828f1abd33766a2828f19b9318e63b828f18c533de168920c98cf161c2c0817f0a9633ec67b8c67256714ac0e28a7aa563405c87452af8fea0b747bd827493df276406089eea55b012407252ab9f0213da80cc621007a406480452a98b1616041038203023e0bf427852a78b1608042bc820701d6039402684d0a54b0a740e38000a5370bdc03a8f8125354a8e1468088a5430cc45e0529f8b6e08b294ecc9b052a32e294dc58b0b024a4c278529988f613c294bc59b07e21ca294ac1910dd6324a949c07d21e14a462db91811ed23fe270ace1502c14a3e0e4852b22d14a362fa85f7004d4a2e10282070872011c01352898b161604943c44109e1465e2db9196a50b081c101850f023d49b6027926ca50703044eb528180ba116a93fc2050402013c0ba527d86a205ea812c669204949ee21c843b093149e6102820102e942fe02e8297217d492e14890bf83a6022a694c205040e42fa66dc64b09e1096612c87b3072e0152604cc0900a6011c6014c099812011466d4c358b62492a618cc35096612bc6184c35986a12d46944229830a08a293bc34b04c949d606082108cdf1c7c337858ca4e716548ca52719f66012491a41af835206bc013526f8b5e07ec2ca87c2a4db0d4491b526b887210f426852698daa1b5c30552678b5e460c70685cca4cb02140985263883a17040d88236a4c317ec2f786dea4bf10740ce8232a4bb17040cf8236a4b710740d68232a4b3165492252578b2a491492acfc30b99494e2ca924524a33f0c2e7524f8f42174241cc5d1025a1e163c28838a49b160c2be854ca49708b4161c7a10b990afe16183bf057d49267b38f6b08264854116869d248f03c427d50ff8b7e43fc27d507d8dc605fc83e524587da02dc1085243821211a427a52418a6e13ca91fc4050e6d47862d391e0a46b169c91a485d90ba0d4a7ecc62b1fb21a5291bc63304d548462d39236a3430ff49084e698b224684734523d834607d291dc5a11f0548e643d8740a46f05b491ac40504351f2605887c88fb710147d984cb02f90cd636883ef0cfe1c94436886f0fb61f2c19a52098b3e4822919c65b050548c62c98fb0a45f147c0aa5223881e0a9c07b86a3244548b620b8310a457093c1d58663085a3b92914c3f90e8e45ba913c7d10f8948961fc8fc8a4470bac3ea887d242948861f983b9085d487e03a8280a43b0a9c340921b81820b027a9c6631ea54866153826f05cd485e3519215882616dc3a15213895602ba908c16d042d483e27f8874a41b18bc13351ef8b3619fc8f78728a363055c8d8520b8e8e1cdc7e491538c56454c34b52098e8e3f22903c53709f542362fd908ca40b165c39452038b420d728a8c2a722a148061be80791fbd46a62cf8747235147fe3f387c5057947f62d091a8a3f701e414047c987ce0c541ce824f0666))) (q (q (ReplayFast.packedGroup 6 0x46c41252bf8b360fc495a820e822f158c0fa4111822e044295ec25f02de0d6295dc3a3256d43c607b840f21e14ae670b921f1ccd4ade1378e66a56b3e947bf52b38f961e6a955cfcd06a94a868568acaa53b412c00586f8a53701e414252898db20d5a943c16902e2009a93cc6330db10f361ed83cd043a46c400a80a3216a0c1a93bc3db079e0d52088c111004d49d611b8f930375492e1aa8357247f013c13352098cfe2e2a902c4a90ce948061f7859b215a3e9439451ff82d2009a28dc51b0a65473e1588306a37f15e42c592a709ad46c610d91b104390dc618983db06e209b418351b980963bfa8dbc04b20b946c602480e8a34b087410d80490df1465618d83e4a30b03dc116517b8322089a8b3cad718362f928aec31b06b528d604e849686730fec19c8a34a2b700740dd51438b4a3aac265821ca25f19f4763510980de0a021e3c3c705cd02a605482b4a1fb0ce41f250f38a0e1352878c5b50459439e3cc8c1aa1c3141c88050df883a0f92771c04b1dc5436e0c885b504553e3e33e85031f1e42ce33e9204a15b166c92250939f16166c7d29244a10f19fc763506187b60b6a82fc3fd043540c62df84f6a05f02ec932502388ba153a805c4112349401e2c1915ca00b10348df4161807205827ebc05b2495096601a82589f9f018c86d4fc580c2408a34dc00d0d353ede20891ce990312946404f9d80ba115a114c5b504510cd61d583349f1b0ff48db4ef5880646e2778c3e92329015601580549daf00d48494e37807a3bd229fc03b21dd0dde0a8837683ff013429f414983fe0522154c24105511e1e21a8786894710d42514e1587da342a66ec5b719b9334e2068cd2991f16ec6474c4787e2311a620c59d1881315e09f8c569ae700f48974d6f8ca6417a6b2c06922b5357e01d85509aab07749004d4580da459a413c049104d34ee20c8f9c8fe708043f9423b8b8608ea266c62f099930461a18c10981318c46044d3780a63bc2697c3f9241134ae2d3923e9a53014c8304d1588324972687c59109fe173a685c59924e933b62ca83e90aba17347e1927299c7087493880e899bb104c3a04cd787e2166c3cc8f6d041e46c47bf4cd38b664612649c1570415323e252850909ed32362db8f6b1ece08ac1b487409837166460d423b883e047411d4c898b5e1732640d0f309a531de2d685950b9931ce0d891188e731ce41154c6b845a45b40974c63814200cc70a4c5f8b6a06141154c5d8ab2174262ac5c318a304347b94c4f8b9a38343a04c4d833a10741c74c478b360842620c4a50a12135a61cc503025930de31482da982f305c27b4c2d8d2205f260fc7670459306e05c8210982f412c03b84f0899b012c16c826a8987130c266858c82c30cc40b04c11829a450a606cfeb1c6d3026028844e97fb00f431090ee97f718ac8434bf9984e048c6244bf78a0e41b23b7c6210edd260e0c18c8491e301a4478476f807a1dba4a4c205040e247448f8026921f006c81747b38a0e1a4a3b7c4471f6e40223a5c74b039a1dbc3d948f18c8e3e323c4c69301c21a523a5c62121cd1a1e316804d099e113a2a6cfd70e51118e230807e83f3012c3434007997a001c0fc8cab0a9a33b4655854d08c610b4601454d8c460b4467b8223009620a42fc86970a0e402a29dc04f19ed088e0298cf683f307e423186230cca17ec36c872d183d07e62318c630c4643148188c1a800f32f463184630a76001c31782d124ee07e494e8c11181a1c2460b41f9997a001c31782d104ca0c8c29d927718c633dc029804f0052002c025824d08c616042c38c4f180e42b42a6874b0f1207e462a8c4718ba314411190a48f13323c6468703192507e602b81f91a5630dc6398d650246070c85990a483f307e42968d731a763204309914f04473f3c87041f983f2080410187890482090c4a488f1121e0fb411191fe8f13260c64087891881260e4c1870318ed260e3c4870318711e2602b80a11dae34bc3848d368e9716042c3854d005230246068bfb17ee2ff45fc8c1b086243840a380a100be14b43c489830e95001e0039288980f4a6c03a8c2c8f1b01d466e400788c633fc6038007001601d4626878d0242048c62f8c388f1b318c29d846319fe313c6448c071abe001c03e8d450a56338c01781c900b24362003cc630a76118c67f8c4f1912301c671802f1abe072402c90ad1ae631ac003876b010d001e29681c900b240343bc878d216e351494990d105ba0bdc1af8c4d000e064a635c46319fe301c100812119ba313409181271872355462bc2d7099603aa627c2050b02161c1018079071a0df47e28549037d30b609d8cdc980f0a6c64b453b88c614ec6038d2924f1301e6039005182114ee2318c0518c633dc168804f0096002c01480531f02334c29d8bff08c630146278c5700ae30b46af8d191872074c0508123010e1edc3b58d450ef243f49494c2d80ae0a746358c2d1a1e34540e79109024642ca669cc0500163e048bd4c6388c6162c2bc90f11a16334c3178cf705a2012c02984d318c6301494d8d6e980b335c6088c050526301a6b7c58b21e2334c67b800b0b024aaa62bcd1f053a35ba627cc57053a313a669cd0b21e2118c2c5858118064a6c8038c07200a334c6085007a1e2118c6858c032536162c2c0900719a649e2803d0f108c6342c601929b0b16) (ReplayFast.packedGroup 6 0x986184826116c50b9620c842e84c30b94041871b07f60484130820308321e9c5fc8865062e0e8c1f2933b1cce0b149a18d9e90cb0da44328d9f010a29bc13786a326fa399a5fcce5725da01b41ed935d013a097c02192d890cb4de45d347a7a61a09821b4c3a5075e29ba130c2e501061c6c1fd81210f4e10941b4831704c24c8499e9073058a0b3c1f28c0717f22ffa130c31707f604841c8936925da098464f93151b3e0b4c0918dda84c34ce4130933686d34d041368283238a48cc90f82812212194403c83688f4f0fec217808305ca0f5420a934d1faa471490f9109267a41cc168935b244913ae32b86a885cb020c1fd812105ca106492e842f0f4e24b45a28b67260a104435186e510fa1f542758ec90dea0c5c92f8c4d01e209b417644eb8e360fec1018f9b24ba170c96e8f73046e4af4275872f10c91e9e38d83fb04063e6c92e87a7263e25bc5d38bdf0dea1a8c33186e51d7e3b2486692e8a63f0c5c1d18c4c8f4f49741af86f50dce0e94742468d87f61b5c346873485cb4dec9bf842526964d5418b80830e360fec09082e5122a2c143d386a30cc64cf475d8cb92543195c8ebd2c50d511e9e18b936923ae06840cb935725410b9618b80830e360fec090841325a209b499e938101ee461498f87a707ca1f5417253818106484438d83fb1576198c65c938105a60f9405c82c9175e4e0e2d190e0a703378c65c82d2a6ff4dec1fd916f26954cf6328933ca6fb4714740537b86be4cd49bcc35f074a4db637386631d0a4ccc73e52b984de4ae2968c5b708260c5c1c893690dc605fc96853338c9a4ccc37953038d462aea106c0b9041939466d793031ca1020e041841726d94dde1f88c1aa6eb1b948cb4f8587e23e129b6c08308424db29b9cabb262e2a529b6c083082a10649a59335084a4db29b8c17f26df104c2db92cf24294db61d28e8681070c24041536b8dca2f7a9b4c317071d4d9e5758a3d25222d5a9b2c06d00d608ca9b1c5c326c308dc0398f7282e30fec0b880dd042d4d7e04e935d0086085a9aec04101394d6e2b8857509f54cf633283fb26794d6603681b4a6571b9c8cb426184c24312977c45d25af16fc2784083a656020c1d9842d05060a0490f865100f208cc76086632669383e9778dc081074cac1d98083265609ce2168ccf085a39cc66883391cca0a3c1468ec11b5e123c244847d1d563a4474e8621007a4522041d32b07f60adc19183b9085a28f47398ccf19a20ce47328e0f1b5e020c12b87ad201a4cd45ab931d04e63dcc2e086f484e72d5c98e8b4516ae09cc5a286f50d46148c765928109de3a72707c1211c1e3b8441a8e5725ae388a707c0430082011c6f682171c1e3a4299ec2610c4a0d52991cd251aee0a646774cf199e22ffa1d1c31707464c8a6c7c65b00ea0a121d1c203062e0fec0ce81ad25da3c8c83982c507ca3004650829d19750da61b48a5b174e02141d18d9e86d34cf41b480f7145a1a8c1d18e8086d3363c95c83691c414d5e1038c9b1982047c1718c48a6ab2d1498b8aeaa69b04849a68ba7163229bc07b8085075e385c6cf934f80d64d3c04e534d82420e949a68e6704de296c04281831b3e390c0368fe125d94d4e0ab8352a6a31934379534f801a047a9a6d30f16094d069a0934ba67a2e9a9a0c1212682296c58280850746060c7218d9f26934204036809ca6834d042048e6707464d1e9848a2ca68b14842c65343851a39529a0c26f26794cfe2da841319a60644967533da62e2c6299dd339058a0f94600829119394ce699c82970522394a99ccd9d0516366a99bd33705260a446d253379cde0a746ce5335968a2d5c575840926113ac67578eb10d563ab2999c5f30cc94ba695e92dc90971a8c33e850310ea387c35a85ab077e212c7b987d125d14cc619f83e4a65f0c641f247dd8fba1e5a996c50716b94cae1fd8e118e9210ba707caa501721dba6c7cd8f1c1e0a74708530f84de4c3a976c3fb00da4bb404e5329862e06749918c4ca64f3c646e082971dbd4b762e1823725ba3dca992c2991ca54c8e1c9865b050a01d4119532187f63984976c25f25d94c7e3c68c48a63b1b9c768531b80da06ea98cc6e30e894c5e2079308a5430fec1f292a102de40ca98acc9f1c2e0f940398ffaa627003c0dd531180de42d2987c3a51ccd4c3620c83fb085d4c2e00a80e6a6131a8c8c293079ed24852982c5b31f6d4c0e8408ee0a603060c1b952ff82fe08da978d1c525e14bf62db8ff8a5f7165c2598728a5f301e487f52f78b4a440297ad0350a954bce9198fd5050201e42a752f19faa487c27a52ef9b720a3c6e6473f8dce1cfa976c04306a54bae0dd831902960d4a974c0f105d54b9e3718cdca5cb04647b952e3859e43828fac6e723e94b8614c8de2a5bf162c33a506187f641841a952dd832a0462902c50317d10ace1599204a5b7117424a52d987f64b62172c2a505c94b6616d872d06b14b5e5a280f715d54b560f28236a5a70ac41f2416388ba13d20afc4f521a20c1a002c163000a057a968ccdd259f3da4115517799ba45dc11552cd8ae6160c26c52cba1662d72646cb57191a2baa964cfa5188d4b1e2c78f82a58b1c7c15783e4a30b16dc8c2511183364442961c67f054e0af2950c3fb07ca0d4c12f90329f2b3e543d3505ba5422e1208cc11920b54b06207822c904b)) (q (ReplayFast.packedGroup 6 0x37449e480610c82362c13c829107610cf611780e5040e4b4a117c04b00920d4a112c3ff25d210ba0afd3850472057a10ac6e726d500f61ff871b05ba0c8c1a1926d0e5a3f6c1f28e551cfe399c17882f30c36385c74080610c8209d43dc8feb04b61ab401e8e79099239d20afc15f042a0894216808313263ecc1ff87370b464f2a112c15f042a0cf40418993270a0dc47d9842d06961b2c1cd83ff0e362e44667939d1cca3f6c98680b71ce64d9c2db8acb051e401210ac99302be3ecc1b88083276a4ec46ed930d016e104c2db8acb14324ad49dd415f9326057c10a842d25d108565ee837102be10b4090808301d6264c2d1939b07fe3f2462b8daf1d564f74093932a82bf020c4c983cd270a0ffc20b8371276a24542d3892d06360f6c189873b0cee48d429d816927421c6c64f8f9b024208bc0af90751b3e4f7410a939682bf385c090868b099639e40af81272756367c00d935c842b102c70b8993246a0dc49c28083024241d49eb8d9f1fc2049c7218191044a085434e8874922b4e844c983ff0e36327c7cd93850106048407593d525a641742d183db06361cec34584cb2756057a1e6d385082e264c1ff871b06e24ed464f8f9b085e020c090872f0e5a39fc1e6923506860f9415882f319c63a0435685071cf10f36041837127624ed44c986810daa04849cd93e31b3e3a0499686ad1cf10dc65ee808313260ee49f283ff270a32342d1892d06360f74125873b0d16105c48a92110e3643946ed930d08164cfc37383cd19ba465c9d5887b01e21f841b850e5874a2d8a646d3e50106264c1ff83b924220484884905127a232349e7937a991b0ee404189932422442433b93d1279a41448b38b630f361e0c64693c521c94f964c99385082e488448a872d27064e1420b922113261cb404183b9122a4844884905127a237949e7cb630d0243961d28bd6922b264c90883ff010604841dc90e5040e0f7448a50e593264e1420b83b907fe0484908808301d6168c38d92d306324f949e7800b02de01040fb81ef21ca06fa9f2c12101064e144c9871b07fe484420b83b925a60c6c7cd80eb0b464f549f1873b0d164eaa9f1c08302424f544c993850dae4eaa9e7c12101064e144c9871b07fe484420b83b925a60c6c1ed8f9b01ca005482e8307216a17bc0758507279d4b4e9698914a7c3170c7c85313a7ae4c4c07453df88ba13ea9eeca2d010a2baa9edc00b02e924b61ff93810e75233e46783af12594f6607793b2a55b0ffc009926912df0d5c0278354922b4ab48a6422f81e2209448a896f045e0f329ebc015001603a29eac021002603929e9c5b7082608aa9e8cb85074a2ce2646d3cd07da459c3cb879b0f960b0415f83c3052e323294fc413253d4f3e82e80e502be00849d553cd954a0e945654993a70a08e44c953cb824203ac828939ca793076c728d3b3008a0d4a4c9c3f313260ecc9c2841b1c21264e5ee899307721d245929367024229f40c180851ca1442609080eb20a2376a4c9d38509830fcc20b8e10879b264c2df8f90842b0f6c18390d109ea085426083cd221219442df907316cd44268848306a78f1a647634dc1852637029e2c503017604c29e1c56b0a654f060428a76a1970ac406890caa77f18a43128358a77b117497ac5bf25e94cb69de808526594ef62838a768def196c37b52138562484a9ddd2fd1ed21d029dcc7630d654ede1f7867f1082419439253b586d22d5c1d38a3ca7670d4c9c58266a763293457d929117094ebe3178694a75b1bac3a250a78e3e429a42ac7cf10a94eae35286a70c154ea63118665274f17e434a53a58d3a48529d1c1ad034e009a8cac71d23294e86024804b06b14ad63738aca9b4b4ad46234d9d9b4a36741478d9aa6834d0452d5051a0a22ac405c8b8a88b7116c4018fc70a7d4ba69748d2aa73f28640428aa4a73b10b46f6516da2da2a129cdd35d008200540725399949a021459c539794de02145ab53959cae4e4e036935ca72346f45405051816e414240ec81d0a5d4e3e28f858ca5cb170c7c892e4a3ff09b41c7469b87fa08042d28e3f0fe61a6c8ff905ea71b3e8c982514da71645341a94b2d88222cb28bbc5b708263dac7b39176a7170d4c3198356a7131b8c2a95387883a0e4286fc31721bd1cae2cb867d0e554e16090808306214e061aa862f24953e367c683d5244145b60428b68825745b4095537f90fe1ea462f537d9ece33729bdc73b0b4603ac6f25379a5660b020dac07303694d5e1d7808503b14d4e035809ca69b013482e53478d463de62088f78a68712bc6b942eb88221a8c1755341810a2d1299ec4191ee54cee2e18f7c90d703c443553218cee05f298fcbb5262b4c5c592516787da459a6dec76510fd1d463a8808a965b4c245964dbba56a42b256ecb97016e2b726d8cdbb1b620a646de530d95f602dc54a530ba6d210a41c952eda66e367c73382951cf94ba61a69234a48f20343c184bb025a127c92347398b6a1ce28cfc50308221a8c8cf52d99ec204c281cd04b001640e28fad35d00824c2a884d0d109f5301e0cd823497f3169c7d982d70e7521961478e6684ff49a4013827f035a4da23d3c24d26a51a360d091d887474d1c52d40838612020c5b142739ece098620491f4810709841d98083085a1a3413991c521462ed433186a31d7509ce130842104e5) (q (ReplayFast.packedGroup 6 0xe8e0bb84cf1c61094612883a31dea0944184825107ea264c42583a3185a233c5f48abb160a0fa460d84130b6e1e5c7b58f67045646f466e817f17721b8c5f6c56320452fa62818b630d4610449848a9507d2306c33191b50f352cb605c92d91835212e20c884b085d264e12883a31dea30b41fa830913262cb46d793dd262e4d02596cb6302424d3c8fa8e231bda04943318eab091e3b024c9cb63007a106417283bb24c6264c6d7939f268202141f4841114ee36f49c84993a4c604849ca8e571bda0e049d88be8874709441fa803d07460c248b7899310961b749f18b2c93270b94743934b073a4cd2425c3b70832345498e8bdf0dea4ec21d1c25106120e8c128884b165a0fac9aa8f650cc63e3c467cb1f262e2eba425c25107ea00f409082e508322fb47b283bb22da4d0484e841110964f021d1c2510612233c59693731326166c2088c8d1de20e8a467cb6304a20fd401e8121083210bc1dd9263119e36bc8b6939f010a4d047cb938d1501233e1dd8e5706fa3b847398043008a41c4732828f119d2fb620c8daf26ca4d7a5e8c4191cad20862089184899f0bb49598a1885db056c56b4253873a4ada128c03d05da2d4412886631f4200f45a8866316f62f4433f8ec727523b02128c03d16f62d440908ef315822f4405b83f927fa462441086631d8239946f68cab0c46094412980eb18ae133c73986651d563a4432791491d3920860be80eb1c150bb6176803d10422ce43318bed1f4334ac8f0862b1d8249843324bed90422ce4331803d172e1b4476788cf9bce3b02410c3f7007a20849fe88cf07362b7441091e10cee34ac36585a707ce080401e81210fca2d9c37291db062221e411c8cdd15d51f9631587e4919f00f41fb882127fa233c56ec24f1cc9233e1fb82e52252488a410c03d1042093c9fd80b101763eec19a8bec90432da4368867f1d9e3f6476346e1a45a10ba176cb6315ba198c46783f90dc22e1437382ed27963b04768817d0d164312176c03d16c62b741768e868dc32b7446783f916c6198c558803d082a3e841db9399149a056c9e58ec11b5e38c40be868b008632ac86288210dc20e627d0cadd22ce233e01e8b6305da2ac45cb86d11f423e5c42d8871234e1d94373905b119e500e1db8e86a8030c4c8bb4add96c600f41278add27ff0fe473293fda2fe47e439a4add96c6093c01e8e6527f647e48438adca7f737b48378e64a4472d149118aeaa7f341bc72a53f78d464fd6153875c8fcb16fc36f86010fca129434b53ed8cfe4fb28edcfb3246a02c40ab91daa7e703c49ef53f181be0862980d27102212cb65968bbc980f046460380268d8b196436252fda5fa1e943f09300a7df0a9c1f38754a6031b9c98053ed8da21c92980c315073e4c029bfc41326fe46f2336c62b04021b7c300831f0cd94f7e2df93de8cdb0f9433682b5043e003400e8178a7d748d49388178a7d31f1c3aa832705794f9e7d7866927250c9615383ef0f8e1d5419292c2a41348245f68681172d482633e9208a7cb170c1008f9b0b4a1fcc2528f9325c930b62018c2ca7c71b4476753d18c621b7a9e7c62f0d254f3607b8c48a793007c00c811e86e70e7c1b943cd87e20f32364c6c90a3e0c829e2c31f07212fa65f480b915b54c7698e925da4ba1bd29ddc01d001e039a9dac01d01cd1f5e0bf823a86671f5c19953ad8b664eb2950c45d0935427620e835f04061a8c76585c3046e3dcc2778e9d213a39cc1c192a0a7631b947684dbd9b7a306a9cec04101cd4e5e33e919ea72717bc3544393863a0e4a4c9c9931779057e2cd815ea70b3d9c8de53838c8e21229bdc4a505f2141c27b53678cee4d9a9b5c0f1232d4d9e365873aa66f1afc379532d8cee4892995c64f0c154c3601e8bcaa5a73d9c7db52b382b629f2685d1e32566342a968c6bf24c21bca95ac411081a2e9a8c4c6770d0205f45e2516787f210ba884c2a7174d439620486a30b66462286dc26d05cd429e20686eb208e334a828c62904d13f86177911485db0eac5bd42e985da0f0c1744ef3807a2b048498b7a9bcf189433285fb0db532363cf88731f2d264e2cd8a5b02bf057c7cb491587560ebc53248cf8b363bc48568a4c90cb010c0b943cda6ee3e9485943b18816436a1b8c5ef0db50d0e55d8b05067b166c8c9918085e71e64107427f80a63bca0afc8710eca3bc2041c00f002e0272030c01f0022039a01ec15f07660484041899300c24e1401e815e844b219473e403da46a0c5c2d3892d24da0ffc20d871b04020f941588ce302d2429c7cd92711f6648441128fdb26d209fc01e8e551cce0a349c98d9e84ff4da418b8391119e49a4013827f0c9a01b499b92d115d501860af83b300c20484041938513261c6c1ff815f062e106c19e842f05e6168c496872d068608142c584d91a6e409c1a94343862e1c6c1ff841b1f36429c1f28fdb05e20e449b493d9001e002c95686ef10ed0bce4c983ff270a057c20d842f00c20484041871b062e0cf48289109184e233c7cd90a707ca3f6c179839126d2379c1a1835706aa013c07743438e5a49a46f2864d0d56378a030c12101064e144c9871b07fe057c18b841b067a45bc03085a3125a1cb49c1899280c3057c0908083270a264c38d83ff062e106c19e81c106be0b7419190512212309c1f28fdb05e60bc49b48dd91bce) (ReplayFast.packedGroup 6 0x8362cc820c9f1b0ee47c650bf805e42fa8bdc40b22f5484e1fb82e48d4b0fa49394115822a484a159c6a50565136e14a84daa417167c90552418b7e4902924c5b7249137e60398df88a9b164c2a65409905e322270cc5af1c321732a03c55d143d50162c9859511ed500e1f68210a227091c889509182ce42428e8d1d110594ffe2d885cd105a3d9c90a53fd9f4a477a9fdc07920ad4fde2df84faa58303dc96053f58afe162427b53f18b7e152a93bcc0924ed342e2bd8d0aa7d3005400580e48f431e842e753e38cba182a1c6c38d0a914f762c88b58a2330e3488c9232a797471492d8284a787007400780e8a78312d46ef53b9829e05d29dbc5a70e754ec62bf858909e14eb6117905ca1bf080c86f53a9a50e086a9cfc5911755424628f9090a73316444fd53958b4e3ecc0518ce2a723492c2fd86d8a71b18943148354a71716bc2e753738b2a164456653658dce2b229aac557164549a61ff92690e754d2e93b82da989f16bc62753458b2a26da9a0c5a309a14cd618c83df06364d1298ec5a509a14c0e2098c34a59705fc16148e7927a02dc47352b5937a26b470a89c4a51302e454440d781ae009a848c3192121489e2c985950b222b4a87ec5930b2227fa112c2251ca93bee7138e5b1d163bec73c4f15801a002c08f4edb8b26165456c4ed38f3238526e8cc0906a9370e3878de29b23385c73c81251bb5362e6c88d8b1b86377a6d9c55d1b65370e0918da09b1704940938d8a8f431e841154d919c3637440948d90858716c4161822a9b6b02ec05b8a8e9b67155c53d4345868a43f26d8cdb51b8636cc147829b1b61370e6da829d052636c26d9cdb3052a3b4a6dacdb51b860a2c14b8db09b873c541468dc29b6b3b9476d82911b6948660b781670231482631886d8a3b73a8473c870b1d4d46b60b3816f1049067e0cf85630a95456e039807526d144262c98591164143162fd85ef0db13e862ae8a289edf1e841164f0f921224048ef89169de7164c2c88be69a17160c27d4be186ae1afc5b94bbd902617425d7c55d0e2d2dce9c59288963f16b42974a07802a456a4e4c6070bea1b7a48ad0c523c51f2620e8c548ebb03043408d0a8cdb103c62f436f9caa45d473e4325a7863ec215ec251064a0af45a889f30fa6479c5878bc5061a2e7c351830f0cc62dec1a1d2150d020ba69dc887c857b09441b782bd061e0c244fc831513aa0e7420689eb0d4609bc7798a070b7e0ba43ae89c885d3106417442bd86de0c941fb866d0fa6479c18692b3256a245415e85b7068646b458f4343974e2dcc5d7824f0d020d0c91a87c91f650d0e5b98baf0d020d0a58fd109170a2f5c12783e70d024d2a15ecafb160a2c6458f824f07ce2ef41538681057924565758b5716722d140fe85b7062a4fbc91347e5881a0f9c9fb466d84a2280a1b7c36f061e09444ea836f064a0c244f586a304a23d9477a89fd141219f42cb86630da23dbc391436f882a0c941fb87e50fa6479c8b7830d256624545f0836f0e36169c695866d23c10dbe1b7824f15f62e2c5b98b970b6e4c725f0caeb16722d745a281fd082616dc1f38681054e3edc43c8f6d27d24b2c8ed8b688fcb10543f283f7073610ba3f2c251062208e44e4841313be0f9c10093411412169c69591e10d9619dc8ed87e510f246f4503436fa4120d0e34c8f0c864b4cd43e9832506862d445878bbf08260dba5dec6a324310dbe187830d16f62e7c351826f054e0dba3aec5b723590d0e99a87d3064a0c3c18692b5191a4d541a18acb15622aec98183e727e90d0e99a87d3064a0c3c18692b526aa1d745828ba716e616dc1ce824f06863e845de475d87d24cd43e98325061e0c3495a9355191a1a8c5f085b70eba0fe49fe8f0f26c91d7695a875d26cb2e148d6c39d23594d566468b39168a2d5c18a93ef10f209825f0cafb27ea2c623aec6a307d20e8c153875d17c147be5a2874516ad0c961928bca87471a8c1f691ee864b4cd43e98c8d07464d548b783f907ea0c341d58aeb16722da45a284130b6e0c94913c8791f6d0af691382bca6ab24541d1532d8af24cb400343a3a8060e8a9a5c2bd218b4b4c3e24f0f849e1a8c3318f0f1e5e3c2a7d0c3f927fa1b9c3318f13200a3c2c3658fa121894cd612889d513e64cd418489df049e4d049ff8a08a68327cc4ea833513bd4cd612889eb0d4627543318ec11d963cbe807864b1e5d4c761f592fd9f6e3e8c8594c51881a4bf23e9c5c3083231423a2c6a30b6e07f418a840d27de0a9c43c87a30fa61d14115836d05cd4c367d18728a6030c549f752b7834209ec1ca52b3a0de45e410b522d870a3f6a48ac91516a20eb451e52238c661b6a8dacbf30da22f2a3a5c0310e9546be17f838aa34f129428384d0a0b74f2482d860aa31343940da5109a2122e128c2c16b042d45b60f08236a2cf020c98d5129808a0272872c01d002e047a84ec1291bd941c61458e5aa0b7243c010811ea04713bc27384929fb345fc8fc87329f43188c39a4ef3881a1bac9d69045235d382e91a81652602497a1e3c26f074a0f1c8d74dbd8d462d12646c1fb03fa2a523e4c1570f91315e2d2816b27e11f8e8c5871686df0b9c3ea887d04c10ba611b8f7302fe03c41b787e305d12fa615390e49327064485348cf9f7602c49db484b834601ac0fa425184a24c32267c6631f1d))))) (q (q (q (ReplayFast.packedGroup 6 0x19343288d4b1a9e33e433386bb047e20ea619c1eb1a2235446a18c330c9a1c1c6a74c3383d6344431486110e3e1c7438d82450c1630cc498867d0a0e24a2619c2450e3a1c7c314860b00263bfc0128021121e07ac693829119f2516c8608ee32226314c619830b096a048c44b4c0fa656138660784e106cd308e0368cda89c3185c2708cc2981f0d9c35586108c2f07ac656461183d6511c3da8611288235b2308d4410c2e1842431cd7b0dfa310c7624617a882185a308cd610e1249e46bd436783d635043da8d5706ce07ac6a087b51aae10ec38f858907c615fc2bb82450c661b14911943c86cf356c37e87091aba310c6a941eb8c22308c8aa8c23194e0d9ca2c81eb06fe35b430c8c7d1a02303ca278c69187507ae6118c7d06ce51641bf81eb08a216242bf86b11a060a541498c151a3a218c2794c698fee154261fd45906fd30be32586a918570bf42794c2388a20d9c9d84c0f88a216248294863808a20d40f6849283d707ac65342d980c643aa0f5c1eb06ce516438d8b590cfa2d920f5c36728b21c7c38d81eb279e35620f5c36728b207ac16c837f181e35b21bfc71f0e364f3a0f5c36728b207ac16cc4b116b107ae0f5836728b249e432f815708a20f4c38d83df10c6357c37e87f516ca2d6480684970da2140c5a682d913a640b41ab837f0136024c41b8c2a90c735ec0fc8c3e83d707ac308c3671961154601b944283d7154430884af0962218c0f54c0f8c523b8c61e4863809e18a47718cf7187907ae25884af228207ac431914103f23474a1c8d6c90c730bc61f870b187507ae1b38451107a0d243179179187a124c24b81eb1a1203640bb461186ce51645ac455186ce51646388b59095e12c463d81f918450d9e1b385510aaa114424c927906ce32ec2a880450c7218446078d3918d211646488863181e31d42a84c6990063f1c29f8c7f18d231d63878d2298d305046844c0f8e121542431c1411dc115462a888631906303c3858d16981f320c431855128ba1c2c69248af8ac622ba431d279198d183602e802d039a022a2a8c86324461544a2e8d868aa315443068ccc86ff1c7432d837f0de5183643183670e3a51743068c750c7231e437886f30a4615141bf8c0f19ea31a46458d5f00ce425a63cc86328ba196c686886306ce51743068c75181f218c911945d00d243ac4018fc7181d31d66988c791abe1fd48068c750cb640b46804c758e3a1bc4379852306fe40ac680460d86ce1c7441e834903d645e430685ef0c5e0eec378837f0a46123463a8d31182635b468080312056200c7e382cf088e12d461d4c759842343414a945090c71544228871d0afe16146968d692446359c4318c75107a17bc378903f0de5218e228871d0b0a15fc4318cfd0fee357a684c0450692079c65bc08302f1320e1b38cba8aa31544a2e8cb698fb1c7c17c84ea8aa30d9c6bb86e30aa2488c6c44c0f9b0e34fc6af8c82907b013c8984617a8ba35f22a8cd770dfa361a1b3c48b0c525104332864d28920d9c6bd8d610dfe3b121b3c48b0c5251246079441201e199432685510c6e428c219866706ce34e46968cf51a7a185c11f90b70d7647021b3c6670c5219943268637214610cc30c8c7d1ace35a46b58cfd0d7608fc41e842d0f720d9c68b4c7d8c5219943268637214634d46c18d0918fa42dc89988091a461ef41b3c29106cd34d685287f5201a3e7263ec57f08a216142a480811b06361c63f8529039e29ec21681f68aa334d46b18d791b0200c430c90b710063f1c2a8853f1afe450463e4c0f891e18a4a2f8c190cca122c3268c0f0dfe3072a2fc629289135466a8945d8bc217b2a2dc5890aee5104a1484d8a8b316242bb84d303f213422f6c71b0e91135e2c48577044650ac26b4279847e1aec1b685ed0f7a09e2995ccbb0f6b0914314932a8cb31c7432c87b4a8af01640e391388e9b00c43a653e38e3e1c7421d93e2a8ab435404552798e3a1c6c93c54538e3a42ae32d86f098871c7432c85410de10b6638f871b1d8a310c16c93ae8c27184c85552238e3a1c6c1a59222a1d3448487454518e3a1bc4379852306be422e845902aa6571c7c38e843b2655513e02582cf289b04d437c544b88761b12a24c71d0e361b6293ec05324f9511ea208d48a88b00ac0948088a88712d422354418e3e1c6c16893aea87f1b945d2496d8dca25b2a1ecd5d0e0a344a6c4cd250e0a3622a1dc71f0e3a091421c86350c1550e63858d7a8c23184c3088d38a83b0fe4a0e454d89fe19f42a654378d0219fc4ff543587ee085a132c62905a20992a19cd9d05360a54729528b80864a2aa18c6a31c3950be28280f7264d50b61f7867f0a994c9e2d88593183d44b62de8419046d43be018861921dd1ebe3d7912c9b734c9c148828b1b714a8e01792a2a8570b3c69b5429859e46e2a13c5232057191c8154e679caa399c1468d9ea84b16c42e78e0d19b93b7676e8db71b8a0a2c6df4edda84a0a5c1488edca84b3b9c1468f16a7b7005c9ed54238d022ceaa10c55d0ba1507e0c1840b058550763a38736a15342a4115541b8a1a3ff2a0cc6b50ec620caa0bd215282b38342e85413882646f2a08c6631cf91fbe15387ef1f6d503e2d685570b9950361f4820ea81701d479145358dca14d288ccd8f223149ce2088c4e97f3098c132800b0bde42d2201c40317f1) (ReplayFast.packedGroup 6 0x16c42078f6f0b9534b62ca88ee9a4f20444194d25914a49644a74d239da620ba68dc5671d6d245e48b88d492a7238c35289529a2f46444174bbd977a21c2689c5930b222602688c5cb1f861a92684c3b3085d245e03489169a0316542c888e899fb247c47d9317111d33e67c189c899ef15742ab88cc99eb1b447ad4ce38b86321a66dc02119c532c606d84d2995b17f42fa801b00260c34142830f0cca099c6d84ca7880a087a1abc3f306ad329618a83a1132532461f983b924420f5418793b2833f17040cf4c8b813607da643c71b0402169c7c84c839e8212d47034357862e0ecc1ab4c7f862e0ecc20a838e98f7141444b4baf8cc62eba63cc4111c3131d66688ccf1f2125a6368896898e336bc1468e7298df048405b93d51bad31a699c8e6698b714042e74c599c1a1722629c59d0a123ff2621d215111930f66098c3c987f14342f44c3d887610e42868492987719f433f893e985f16e42a54c0f8832451a605c5a10bc9261e21d843f1cb1243646e80b9127d1e862d8840b0f411fde2fa86070db107ae39081eb0e910db62fa85fd087610e461741eb80d21c8430185f5087610e4286890d03d616742ee85a10d2623a424a867d1d1a3a8c25885031bca221c099830283d701a439087f7121a17f42fa80250036004c30384392836303c2b2855f07be0f4c0f586d90de23334477821b02f20d541d990b51fde25b464e836d190d243666887f7087a10fc47785a1119316ec2c647f7840223ba29ec53d18151ed63da8f848d8b4ff470a45d58b56173a25bc24104861d5222dc40f285d0dee2cd84b7252d01a6486898b0fee01a42ea8caf1962303c75540698fee1b1428c8e9f00d2082401280130d8a10ec21c8519092a026c0ba87f7003623242f1903b1c4e16e40e281b71c8d01a6104802500261b1421d84390a32125404d817509260dec3fb8987119217f421d8e271d2607440e28e791c8e20a47fa8ea31cd6186403486470ab6116a4c3ce9f0bbe3ada362c6c512f20f3444f490d8fee166c61d85d10b9e16ac2d885ad087610fc4868987033e218a61dcc3b12f210e441787991eda311c94b80b10cee43ca61dc37b187620bc3cc8f6d188e12d494b4c3b8fee166c9c54c2f8a1e16a6332849286f71fdc21c8e8b06f6143c2d4437b8fee0dec4c5859b188e1e6c3cc8811105e173c2b684b90a0e173c2d58c3a8f67141c44b45a98fee0dec4c585a90a0e225c1f8859b0a9a42cc33e856d096d16a605887b3017216a23d9c7210c0617d43d945a98a0e1fdc1bd8c2f04121c842d44c3b887610fc2e885cf233215742d8897b1186067c4844c2f887a10e426c897886f730bc1bd84390bb2177c6538ca51f2130be21c8e8a981717f430386f08d8b144c36247f78fee302c61784391316329c7488ca5181f17742eb8f90981730bc2aa859b181e302ca044c0f985e166c607882f1879303e27e8439181d1fde61784fd0b3610e43fb8c3b131630f44178c0f8f323db46074c3d8aaa322261dc4fd0d8a25e2619c65f0dca1c42617c4fd182b10e421d8493182717f42fa86648d8b167436244b389663a32607cc47252e02c433b84d512f1302e1f887991eda4bec62348638aba23223fbc4b1095e1aea3dacfa5252d17562f08ccf0bc217542ed8cd11f211b1621e843924d6134c33b80b10d774b2494b437b88723a421bac37b06e919662f785f90d2d18de0ad8aa08c6b015c09380888c67016401781c7052e022a317c0a102463f3a30bc1e1263518461f7867f0b261ca22a8d19d24b914a630c855089c31384722852d1d35138629585291c9d135e3818e8486ff1fdc9a143678cd24e4c34943498b3e5072131c26306920d9c6a981eb287609fc26b8d130696356c38486ff06fd135e383870f06ff35743268d5686cf07ac02986351fd9098e131945d19a10d2627e826383d6135c89e41eb86ce13f430b81eb252601f431b41eb84c6185c3da81eb06ce0d246988d0100621864257805b088e1ffc3b8837f01120a4468d842d1aed0dfe30b87b503d60d9c27e9459024e04a462c944f18750d2627082638c2e1ed421d81eb06ce13f4a2c871f0e3a09141bf86c51a6635b401884b1187a012c3088d790caa182c3198d7b0c5e340c14a805b289e0b3c62d8263024e02243b68fc71abe1c2c63d83491a3918be36286170c2235e403e8f808c231b141b386170c5e340c949869d09fa1842317c6c506ce0dfc69984b1187a185c3da8d6d03d600c427e9459052a4434a278c5a86ff0d9c27e94590c5e0dfc699462f8c2e1ed41b384fd28b2302c0f580310102185c3da836709fa127480187f51ef61b14317861703d61aec681863b00b609dc1af86e70cb23b1235dc617048a4f8c31988628c5f185c0f5836709fa516414e837f1a3a488c43141eb8c5e07ac3da836709fa516438f85890afe0dfc6a486ad185e352a317c1eb195a0d9c27e94590d76303c317837f18291b161b384fd187d18be23d836709fa516493c862f0e120dfc6bd462f88761c7c2c483e30afe15dc1228d611ace18bc37e86c51ad1303e35d836709fa5164605c37f1ad91aee2708cba8c6f3e04308c2f727e91386358836783d60d9c27086110c6e351c23b8c128c6f1ed42478c0a8c2313841b3861103d6303c6938d47086218643148c332266488c6378d4d1abe1fd433286370c96)) (q (ReplayFast.packedGroup 6 0x181c37980130bea099c7328ed10dce25923fbc5db0bfa17d4332860707ee22443fb874922de1bcc696453d922e16c429e88f691431d24909489187ee0504076801300423ecc2d3921101d2132c4e4873a8fdf3ed447447b38aae495a355c4110fdd07a6355832103d2223420788928d570c840f485a9a862224a29ec59500d2494469241e983d212d62d785cf105a20bc7b3879924b23edc49a43218b2a4d140f4c8e3262e23520bec891110e38543d9414181da13f42ed898b087a10e40a0830d027e05f421681e9195a246c48f85af201619dc3408fb5125107a60be842d003600940098021061a444c07681410bea099c27e85db1316180c34a81e91dba145451a417d803600940098021061a444c07681410bea099c27e8c750bb6262c2fe86650642246c48f81e90b5e402c1fc86770d0205f44944321804a181c6d88cff076e0ee41908d3283d3246c498891f0cfe16bc80540ed896a03b404d8439087617f42fa853c81db12d407685fd0bea10ec21c8d3f0b4a0fdc10d8c1503d214f63328496896b251c07685db13160db421d843d08721aac05884b50a7a34fc454859507da01a4a0188d10f364d043e5867723c622ec08784f48a7b12d407686ab0162176c4c58cb1110614141b6843b087a4bbc27a8cf701e220e225ac0ed0bb6262c1b6843b087a12d4282853d19624bbc87c88a126fe223229ec0ed0d5634fc058836d087610e42d4853d092916a621e85db13160db421d855525de43e427a80f10b521654479937f11a916a62d49403260623522d4c799281112d62d480ed0d5612b41b685f50876004c21c8e8b1d263a9425a8d730fea403485d81351c351aae21e843909a630ec26a453d826613d2076c5f5002633e407684b584ce396a076c6030bea1a5c67c8c2b01da10ec21c8c13092e33e41b68013004214f43558f3f1e9230f449f86a3096a24d470184f5021e03a261ec01300420ae461e8e028d5714f421d84391826125c30185f50d2e33e41b6801300421aac2168f2b0532246c15c8c3d1c091aae355853c987b04f4074453d8872180c2fa869719f2304c7a3843b197a30ac2498c75187a3d2c3978f91085a3cb4382853d1d8930ae60986030bea1a5c67c8607146a30ac7a38c3d0db23d2a61ec70b085a3cb2076c013087200848f08f4d01da320c61e8e069857180c2fa869718553406340900a921b24344484cf98bb6262c1b6843b087a13c42e18d5108760db427a88811a02353c078843d25de35342aa85db131633e468993029a0310ec1b684f501e210f427885c31a9a15542ed898b1a024c0c6a8c4ff1211353e2ed8c7b131535362ed898b18f60db421d84f5087204e424a4c7586da10ec9d885070e36176c30185f50d2a28d43a48d7c987b0ae449f45db86da10ec21e8c3d0bb6175c2f084f08bb70db461e843b087a176c63a4d338842109c1868d328bb7176c7194c758b7631d2466cfa323bd22fe0bc821e887f10ec21f88bf119a17040d88552915f17f400d90b50c0e1bcc7ab8f5f1e4e3c444b68703051e22bc7a84d3da61a485269cc4b1095e3792658c43d087232c24c8c9911a723d643808f349a731bf43858f3c93233cec7af87051ead25a64b489909a5b3b4476086fd1d9d30ee30185f51a7a1a5a474c68111d130ae7a68a359876253c340898092f33df40d885669223180c2fa869312f23b1a2d4c5fd0bea10ec00d8013087228d2272ce8b27823a8a1b6c5fd0c061aa4272843b087a30ac4888d390bfa180c35484e50b520db42aa869d1a5a262a6a3d4190ba134b628281210b5e351ca0b8439087a169426980b1263a19dc6218d2d120221343e388751a970f0c1de82c09a8f10f421c8d3f0ba220b47b392151a82245a696c43d08724c7433b86b4922334e42fe86030d5213941b6869d113e16a421d843d0872043c18184f309a616fc2dd80db1316155448884131a5a3862488c8d5122220547068c769a7317f430186a909ca10ec21e8d39185716ec615496d8dce25b269ccd3909ca17f430186a90e92262c1868c7b1d5528d63328a349a73180c2fe8d4b1a7133e630185f5080a46cc34b873b19f2159a69cc5fd0c061aa46a385710b76262c0108d39080a0c248d84d478bfa180c35484e5087610f461544e58a1a17f430186a90472262c6a684e509fa0db42aa869d0a0e174469c8c870612351a6a6c6030bfa352e18686a89a6334c438d8d129a93199493d475d87da1d724bcc67d12f1351e416882f1ece3db490a8f0e9a8710ec21e92491201310e21e84390b4a038c26945a9887610f42e1811d09e50db634e86030bfa1aa41b68239187a262c2d485af188621fc4098d0f12f1310e61e898b087e16bc39e92150dc641ec40a89108b5330f44c586030bea10ec21e84390b4a3d94283849509264c74269865f0cee1a5406d8c87246a16ac2df8d4505d2310c39e92150dc6244427085051d3d0db61b685fd0bea10ec21c85070b51350634893409a7f180c2fa843d08724f5426984d51a7b168c34a436d987a262c1b68d3998f6180c2fe86a904721a7468085af1c3a173c1de8413105e223446a90e7121132c62d28cb098f713fc63d4d118b2a344269ac8d100d222a247bc8dd285a23da699c60300420f9418782b49a63163c68082011f2125964b28925049e24ea4b1c8e300d2258a2e5c91112be) (ReplayFast.packedGroup 6 0x4c7ba48bb80264ea245ac01324d122be0099218915b004c8d648a980264a1a452c0132745225e0098c069127004c888488d8026382a443c01327551a6e009869a90c7004c96e48258026209208cc0130231044600981108f73004c81241af802606ba3a5c0131bf11bee00990328c17004c30540278026009a31dc63b00b60a5c01786fb04ee1d2c1d3808a8e97185476a876c8df7016c30a8297005e1ee43dd8feb072e096c1d6808a8b530b5ca2644db80b6136c2d446378e920942303c12720290c0602783008c074ac48a745fd805e016404545f584c617f42fa8cd88bfb098c14c829319a917d614c828f19e5176e2ed867f0cfa2dd22edcbc70d022df22eac1d327050cc6131833119b233ac1978c6486634044196833118d9172e76b9017288916a602d92a289f71c7438d920889b317bc378443f829e3e4c1e5821a887b0f6c1e7835281af093c15f40cd8026033406b443b802603547fb417380264a2c01380cb02e510e631b8b4c86db1a1c9e8873a864328e45b1855916c108a6007907e83d31afc9e241e38d022ac20bed249105903b618b917680d314142e84025852e1d2a00dc5770afe179a009c0ed061e176c4c5801300d2225c2c88025003603b42d785cf105a3d9c7db83091125050696a82e480d3004c07680251eca221c1018069114a1c6c2d193e0804b004c44680ed0bb6262c21e8439028205f49a2888700d22294348934109fa00920bec1410026223407685db131610f421c85a501c6310c26c84fd0d22104c4528593061216a20a0c013111a176c4c58013112e164463d80ed004b0c24449840f286100862098c5f0ab2493a00dc5db13160db421d84fd21f231ea009c5db004a006c46c801302fa23447688ce30e91004e012801b06da03b418486030bfa17d421d860720b64d6c7c189c90806176c4e481c101da0fd42fe85f5002625a43a4916f0cca09a4457401b804a03b42ed898b028216440f1801b0b7e00842838c4280432424461937f12f5006e076836d0876006c21e802109f60c2408f41e38bb6262c0768f650b8634c20a0c0250282176c0768f650b86321c20c823713161d2437d8979122217520a0c0ed0612176c4c5836d0c0617f42fa843b087a181c82d84fb09ea16ac2df84fd087e33dc644882d1ed63d9c0a081e301ee4dfc4af41e38452172a0a0cfb7120900960a0802501da176c4c58309064100962ed898b03c6218c2ed898b028200940769273061222a20a0c5db131600940f1836d087610f410185c309f604740a08d35280a258c2ae927282831c6c7c8858f10c649cc4ad40258bfa180c0f486070bea050482d86e303c60db421d8025003610f421f88e509f616fc4b681b711231054448443f915a4c5c45d414183c60504373843e8283078c2ed898b03d222d437184190406157447288e912da05042e0871b1f22168c4ad8c7b0ba223ce41688ef9ece223a474c3b31fe123962ed898b0a0a5084416882f1ece1e644a9888f8b5e3eda21fc6e30dca10fa0f4c30901d9078e076830903d217f400d828502fa17d433286e319fa078c4b686e30ac6261a0f1c415076e0e541c8911525da078c1ee83df111e20fa0bec6e31a2a05f44b648e38a0a2376208943083d307a446cc0ed061222d6012801b0026008488941e983d222d4468c5fd0c0e345437848b581da0c240f485fd0c06181c2fa905b06da10ec21e93f70de122a62ed898b11c624142828595284907a607685fd0bea0c2433281e9123e227e3318ebe83d317f42fa80ed06120db4301860703d2416c441ce711d920b8c71041e98bb6262c2fe85f50cca141468a817d1d7e198c0f447f78b5e316a2eac8d112e612d62ae926683d731648c14141a80a34d42ae926711ca01a44b940ed83d623bc3fb889f0bb6262c07684fd028207ac3fb85d50b2a220c4178799105a3dac92284b50b7e170c4a587ef120122560ab820e896b176c4c5859501da13f4441882f0f32491441684b506da10ec21e8d43023a13ea441c5db131603b442bc4fd271517561b6843b087a22d445488830b2a491442b879901e220bc2ea84fa91230ecc89541eb81da07ac448813f1f6522461fb81eb0b4e336c28380ec911f17d4303841521d907ae07685070fee28d42fa86030d2a3b1c009802101d228d430185f50d2a37940f588a5129e02ec4c047f78a1e03b23f7c41318bd1bee2fe85f50036004c04e8d488a7b383c146829b1e49135e6388e6484cf0ddc1f241418282004c2fa826701da345420c84fd0bb6262c2fe86070b863df437d801b004a004c0108239222625b40f48e631ce20a2c1468e8522da36b20f4c92b124a47448cc417d876e06741ca4141828203b427e8c750bb6262c2fe85f50cca1fdc9ea81e90a7a105c1fc8891085e05f448d888f11b216bc05b92571b86376a0bec98b112a13f429e81e927aa17f42fa86650026099c21e843920e6123426b817d11ba20fc331872d0fde3ae226bc0130bea099c64f82251cfa39ec91684d682fb262c2ca9073091a13f429e93d5087a10e441f872d1f6a23cc47485af24a205f2479d3d5121a198c6f148e998de02dc97048958bfa17d4332801304ce13f400d8607216a1bcc4749073044a123447983a51e3624ec44a828b18dd23ce1d288e491d323ec46c89250b2a2356373942491230edc1dc842d0bfa))) (q (q (ReplayFast.packedGroup 6 0x98c7f14c7b84c6339263ac26319d131c61318cee98df4d8493a43c788120f1a636c20325c9319e1fc920a97d30f9c5f44c65940e4c4a45dc3fd1175318e32b93ca98bf0f7499a4c5b87ce4fb261ec2f726f5309e00892ac8673098c19c4c1587de4b0a600c587200d2fde1319102868b098c1a24321894a142c818401986424f7449185951542080400c871b0b1e12942df858d0a3e104c9848b4117ee209428388d097ef0c844bc93dc864314145fb81c10b8a2d8419081850ba220b47b593d297ef255449180190b2a163c51c93dd15422d84282911b1f72315c0b280b101a2009c6098b410b7e11a44128bf692ab14144a8c91723312526202914323c1248e2c98b6492270c740cb905891cf05fc18a90a691ab09246688ccf04960f9412283f707e6237c4a884270655234e30285ff2079229e2b285e89113222421285ff111217dc453866507f21c6c1238249049609141f2842d1167319c65c48a787f2018438d86050bfe092412588a707ca0c34354891d0d463302453c42511130fe438d82490496222466783e49113091c12288891ce6399414584211d0d228e30285ff0d5217dc1238609048a1bcc33288a30dce3c4c794828f1eb1228e4aa86a31ea522260308407861a18142ff86a9080d0b8e48e89230d460b8a203cecb0d462472171c6f31eb9018600c889a803f16c449885050ecd00666158019114e007c28283f9084a3ecc09086050bee018477a91430d2d007e09084251145006600c871b06120484008801f01ca0fe420b8f9b0bfe17dc1238245192e309c459866519f500664738c2b0032258498b89128033239c61581210c0a17fc00c8407082a1aa417188d51112234c27e8c1491ab239c00c841505c604849e480f7084a388a171c90311be25542ca850511a90066473812127920fe438d86050bfe091c1258f9b00321aa42828cc105c630044818595284a1b8c61e842d07210b8e64d8c4905c6330200cc71b07f23e6c09088e72792004400c932d12924f3447c4061a3c20182626c3e91835241622e89049887157ca0d4c3d8dce1a8c4aa4c3b87fe1b7a615c7470b76167c28685e691cf080c38d88e698531414a184c158b2a50c2444c019003e047c12389031112244c2828e1b1cd60b8c7524c13926203dc7ca4c079d863a943588eba98031a8c46f4bc78d464dba174c2e924292df62168e72946b09241258cc119860f924b8cfc1281d24e64b8893893c316c47fc49c98b6215742c985cc92ff169c653494d87de153249ec97f129a19f449e498b8bfe17dc332497f8cfe1a044bf49718cfe25c2473c41911cd251e2ce89468047091c00c8023049606dc9c381ba930f1684a0d4943849e3c32196d4331b3a39bc1468e5e86573994743832b065923d633f88fc91b723d433f88da91871e647b688c2865b0cb495f40618022007c0728c2d00c124863518e8091cf0fe47cd48a784021c6c2028f9a833b0674124824b1286229c6148c27082a0f941fc83f31241229e47381210022007c07289871942080445349878242239c008801f01ca03a42d282010bfe17dc12380110496091420a83f722360e3c7cd8c2319323274600863b0cca32ea4a1c8e7033a048412380110496091400f894301ca03a410085a5082a0fdc88d838f1f36308c99c8ca09287091c1228dd71bb20a2c6ed48e7833a239c6148c2713912486490892f0bee182436d86d11bd1239e0908011003e039409082010bee091c0088249003218241258245082a0fdc1db83b307ca027438d8c99193a300436d828d198e2484368892e833b067447380bb128525d60918dae928702c44598fbb124d239e0ce89188397072c6d148c182f607ba0cec19d130e250c05d8974914f10541fb8f9a833b250c09085ff048e182412588c124c61074473819d114d239e12380110032092c122898a9183250c05886050bee09144608e5511ce0ae47d986951cfd23061db88a7817604840088019013a105421388a7010a30045ff8f9a914f02c44538fbb1181272620a84271f35262e7338c4d013906760ce86f10731261e1228247267202c44c58245048e4ce4058828b0532261c737498b9ca60a4c72f898788fa122424784d5088238d2473c0b10242091c00c8245003e0894733847d091239d42478d911cf2047c25882fd1c6a239a459c919016e235a453c8a7016e22ca1b9c31506e52606a1b89db0cfa27824bdc6910e91039e00a800b01cd25e62df845d17ed099e20c85bd26c244b469d82030e360fe46978747085e42e413347039d0a39ec3818e7c92e7142c880496d830a156416149698d3a38724b2c10d0469258e34e84f492bf4bd427a817f0d3a4dba4adc6251f99254e37c8866929f1e14097494b8ab217324a3c5bb0a12179a49fc3f70b4245c449a821a9277156463b4935a25a240469d49318b624b02495c0b726f24962494c5a70d22038c870492588324f9248fc45d27e1246e2e78917905a3d9ca094911827a36c2486c64d0d8e182a451c2511145242604c8095004d241681a907a9203028c024801291f73dcc1e5821c8cab19a432a860a91ef3aa471081271b5923967c28c63188d1be62db86f891b31e5c43388c291a3113406f84d29187311c94b80b10cee310237cc4131ed63d9c94f874301e21a746474137826e1be2343c04d0d0e113c318873a8027) (ReplayFast.packedGroup 6 0xadc7e3934319d500e600b8e8f005a36b40188e850ca2114402e803928163c8c94d82831c42393c92d81c70286122c0fa854f14b228ac07b850f134d00e68608e85005a36b40328055007101966658ccd052e398c0278eff20a20bd419f8f8680ab00b46d6805d1d0a005c747848b1d6a115440188091f8e1dc485290bf1d9a450473140399b5a017400b8e8f006223dc86a8088805b091c03780431e460b74016814b184611f4013812102023a6c04f8e2100c6432422a402d9996320c7318e4f091e11f47548e9b00ce00b2017d0c11c4100b600b8e8f08aa200c7e3934319563b1200bc02d1d7e005c01c402d805e3a6c00b8dad005a01547318077100a1df40628e2100c6019403681db184620dc0908deb014203ec1108d451fbe148c1af80c31ce20a3c84540c3802e36b424180c31d51019600b8dad090600bc06280651dde39c2032c02f002e36b42438eb509c2393c03b88090f7a01547318e9b005a0a3c032908b0e123a141af8ecd03ce0d341dd40c580aa398c00b8dad09063aa40ff8e710187407c6794077802e36b42438eb5005e3a6c31c802d08b20b647278e210272308a02ac02d00aa45047664055802e36b42438800805f005c2388dac802f005c75f8cad005a005c75f802f1cc644cc7428ccb00a201dc727890d1ce20a4402d823f090a3ad40e9824502ae332421982591c4224040098deb013e00ac02a87510baa45a43b6876b0a4a1dd47bd90a106c60d840a4913d090212b47548129018603141f682a7079109660178e63002e3afc665802d00a201dc727890d1ce2191c8998e85052250a42408deb1d5200ac3034077805a005c75f84851d6a00bc73191331d0a074c0408ccb02fe07d412c8e9b108a39c4180807500ed096600b846f1d7d08c63868ecc805f005c75f8cad005e005c75f84851d6a0204118828d052e39c474290c11fea38842408e4f11ee072426d87b68463005c75f84851d6a0174228802f0462393c27081c928a908c61188e71002e3afc2428eb5005e02047fa80791d0a074c24090c11c4223dc3db4231802e3afc11884811d5108c601780171d7e121475a928f0c8e393c3038e2100e608c200bc02d002e3024766825908fe200212cc0171d52096489e8e62802f18bc738846b1d360204016844b002e3aa412c8e630bfa20f403a80791d0a388447b8e4f05b2404c95242598c5e39c42358e9b0c720a6c01786071c4201d42fe4017805a11fc26484c71d6a37ac76280171cc60a6c12c81c1039218ec7274017898a132423f844b0c5e39c4040802d00a217f441e801700f207d442f81748c5f3394317463b8296014426484c510be03ba317c295005a3a1431d8e630c8a18bc6f582cf24da338a322c02d0ed63dec032870b1c9e3b340a58c0924da3d9493e462f8056016ca228fd70c5d11ae03e846a8c5f3aa423f8eb48bfb00b40288ccb0bfa0a7414d8e8517ee398a2fec5fd1f023b222fec46b1d3618e4040865f005a01446658cb11d6a126c3878e8517ee398c3228deb0c5e393c0e48459202617f2317c247005a01440a58d5506fa0a0416e81110c5e3882322ccb11d6a00b42648c090c8911ae2358ea91f0233ca400c7091d6900b667b8e9b19ca3a14643802d1d7e38bc2438dad053a01744004cf788da321a679c6af1d9132c623f8cb099df0adc675cec521123b4266ac6b11d5132c63578ea8900320043064c879d6a00b466a8ebe904f40b473846458e123b32016c485005a00e62448dac805b3ad401c8e2f005a073c32284811c42020447b8cad0f6f015c043876b201a40b43db8e7121323b22322ce2f1d6a073c01680391c42015c04088271c9e01ec03c8e9b1ce2120447b8644904f38bc75a81cf005a00e40bf80811d6a136c237807e89b7388402b808100fa120474d84e1028723dc86c407781023ad471094291bd6048c237854f09c2269c2408142807338bc01c800b00d601dc03a8dad1d3639c401688271cc63bfc82884851d6a32c46759013205500e626d8ccb0072398c2378e9b190e39c40298e2f091236b40168eff20a24484675cccb1fae3a142108338807338bc01c90c11ce100e601c8cad88de3a6a01cc4891b5a00e41188ea9195a0a3484f4cad839e122c75a4827891236b4146802f00e601dc7278e9b251e136e2428eb4846307fc75f84891b5a0a34017805b0c4e333423784851d363ad49478e4f09b638bc028814b195a148c845902b22d20d7c40481c11fbe1dc411894451bd6209c22793e502e932b60ff8ebf091236b4146802f08de3a6c2428eb5251e393c26d8e2f0296016c6658ccd19d61daca22808b1bd60704656882720ae06ec20e8f9a99d707fc75f846f19d33c0c74d44db83fe3afc2448dad051a3ad402d90e883ff136c6f580a3026a07fc3588ec489b703c46648ce91b5a04a435784da99d3121c66c4ce5885a3b42671c70b1d99336e2778e2099b33ad466ac70f198f3b442168e849987172c0128deb197724047174cb180e601dc2704cad839e072471789011c9d329e20293b6993b0edc37a44f9806213e264cc00f001606ea49dc6a51f8624ea64bc69d064114d62d98534874710441d148d18b4a2342180c2630601322614e945698c737d46314c0184c64c8a2bdc57b1801321e1319134921b098c882424b84962432611c043184523a620a88e89907)) (q (ReplayFast.packedGroup 6 0x322472785430062019475486351c42022ca2281c1039a37ac0118cba807300b46d680171d1e001475f805700721db202bc02d1b5a01940028ebf002e3a3c02c847309c611742308eb51c42015c22491391c5e07040e490411c9d01660168dad000a3afc74d805d21d6200c0168dad000a3afc00b80391d1d015602b8cda805b001475f802d00aa3b12016c7fd1cc6016c764901f1ce200b40028ebf00ee3b343848eb508f6016203bc669002e3a3c032862b1da21cb47d78693056e12b43b7405b800a016c75f4065800a227a02dc6af1d52123466c405599b2123466a403b8e5a2fea01ccfc70c2500be18e922e805b005c74788031f8e2ff2012c6010d2d00160168e71004a398c0028dad002e3a3c5fe87f5201a11f402c4025800a36b402a80251c5e44cc0174025800a36b401280051b5a11f474d802d1ce2005c747902d10063f1c0328444805f3a148a08230804b123c7544005805a39c400b8e8f007600140128e2f005e4554731402f80b618841468602804b001401d80251d0a00b473891331cc6433401784411d8900be14680171d1e188402d80311d9a429427c8e370ffe07040e482b90eb6393c6f5825b02960124883400580760094742802d1ce2016c00b8e8f000a3b140178077226617dc3128e631d9a0a3485284f91c6e1fd40e482b91ef6393c6f58901007101de76480051d8a199c00b8e8f0c3200b4738864100760094742805b006208fc2188cc9005e44cc731828d00ee3b3485284f91c6e1fd43ff81c91ef620ec3ad827504ee1af412d82e127de1f7c1b94077804a3a1401790b10bf61992017c02d1ce200ec00b8e8f000a3b1430c8e2f229e1fd4806805b0c060a3473194291bd600c40e787ff0ee2021c0918e21025201dc754400580760094742802d1ce2016c00b8e8f006200bc1468e63226607e413282d11c5e37ac191834b039e3b346af87fb0ffe1e2c3b88005010e02dc1dc8a48805f00ec0128e85005a39c402d80171d1e00bc73191331c5e180c30e8ecd06960992017c02d1ce23b24320803b004a3a1402d80171d1e00c46658ccd0c42180c717802f1d5201f46f58fc51c42138c85c813b1d364a3c72781dd01120adc77b9008811301cc18882dd05f6109c13a83e50f760ddc403942680fb0b5c024813f09960c4409b8417239e03a2017c03b005a39c402d80171d1e18843018e2f0c8200c42e5910d1bd6388416b8135005e4abc188403b805a39c402d80171d1e00c475a803b1cc60a342458ea90b9637ac03e8ec9221a388409a84791d3623c41bf82dd1d8a0b5c188407d9d6a00b4738803b1cc6122c75480171d1e1104762934308f233a43fa403b9d6a11e474d80251d0a44cc7178629005a39c400b8e8f09163aa48078ec9205a200c3568fc70cca3b147688d5f0bf63ffc7664025805a39c400b8e8f006200943dd8397100e3f5c75a847900b100960168e71002e3a3c01880250fea1ffc3b88fd71d6a11e46744025805a39c402d8291002e3a3c03e803b1d3600e40128e6308f23ad48528ecd228238bc30184450c3212b476282d121ad01f601d8e9b004a398c00b8e8f09c63aa4a148deb096214a42228ec50a7638ba01dc0251cc609140168e710522016c00b8e8f0062208c6b290a11c9e0b741af803b10121dc47eb860d0116022475a8e2f03820484027814b00fa04648c4407d8102122c47b403b805a209a012c0250eda3f1c01d407789c601668168e9a8077005c5fe8e8e807339c47648883224500be00b8e8f1ae612b40168e7100b600c42e593431bd63b1402490d70b523b248868e20804b00b4738805b002e3a3c0128e2f05220e6c01880811fae18cc04580891d6a393c0e0814b08f23a6c2458ea911ee330c0088023181a148c401902a805b005c747802d1c5e00bc6d6803b1cc6430471080570072009474240398076398c02c802f1b5a00b47178ff5007237cc72787fb1d9a051c3c58160807700ec0178dad218250a471081231bd500ee02c802f1b5a005c747802d1c5e00ec8608e2100ae021c3b68fc7007101660178dad005a38bc0e681c31d0a3fd4727402fa18200bc710405589223ad2017c0171d1e332c6418e630c4200b4717847d1d3614fc3fa900d2176407c764402d8ca2091c6658ccd005a148c0178dad092201bc988804308fa3ad4791841b09c2052c0ed8c231a8a0e0c013874b1ee60ac42be83e5015e084c077402f80ee3aa400b8e8f19960204018802f1c9e016402a8e6322660c048a08e8500ea3b340e388f70c3a021c3b68fc7088e019625784b11d8a07e46f54055805e393c03b8ea9198e005c747862100620a5c02a86331d9a1db47e38feb268633bc804402f80ee3aa432882471996052c7fa807925363a1418082dd00ca398c03e8e9b08f23ad40e9802f002e3a3c0188057024e172c0458deb0ed601243bc90e3004d01f666580790602398c7fa8e850ca24a6c032814b002e3a3c03b8ea900620204123845100ba172c6618deb11ee012404484950eda077c6064077805a194400b8e8f091e36b424584751d6a3a6c270805d1fea4a6c742806522ae3b34312866480ab18cc14b87ae805b33940164039802e3a3c6f990a51d9900b60168dad1d0a332c01c8e9b08f211d403e92931d6a0c040328e632182005c747915f1d9a36b47548e2111ee015c89b90190eda) (q (ReplayFast.packedGroup 6 0x20c42e885cd0b221c6c303840712ed175637285d48c0f241c8f385051115181621984370b5a14c440f87ab27a5180e28294208bff0dec4c445fd880a169c343897f00a23024227862d194d17de20c82212235172e2e583c5098d17d60fe85ca8a8710dc21985428bab0eb438a45cb886e10cc21a85b30dca206a2d4d1e7113915f637c88d88adf167c3a385e48a8711ac89f41ff86be07fa29fc6f5000914d60b2827489f31684200879d0022086a0ffc6f503fd131e21b84330dca46f42d9881c86f70dec44e87d3098d12f68ef868310de204425e437b8a1a30ac4c784f9098e16f4896817f0b3607ec29a837b12ed14d6219859d0a5e00c42aa89850a6a16cc2358818898f131c48544f9898e242c18088ec86f710c421a850306f5131e263859f09f114f60fe8437086a15bc3d5822a8a771494078822d232e1ea4371887f274a143428cc45d215e4bba263c98f098e314c2dd853b0a3216dc26381fd086e10d42f1858f0b421fac3e1897710ce21e485983f1061a3edc470453b898e506c2c785a10b6e07f42188437086a1fac407886712ee14a44428503238d14be2ce8fdc8a5319f494b437b8cfa0dea292c45d12bd13e6263941a89b7136c22444c78aaa157c2b284c7119613862da843708661b9426d852e898f157c4c285550b6a131c26dcfbd10f6504a263c4370866061429844c587e640a2259c6cb0e3112c62e8878524c912be79a8dcd05223c92241cb5b0d022cda240c3c91f86313223fc5970fed11ce77887dd06e511ae21a84370f8511662848ebc889315ac2b486e50a5d111e2478da2839f1adc42792148187073c061444582ca0bea151c049276a05d2150c5932326460a13cc663010a0ebc8dd86b703ae04bc15182a10e321c5c33386a100be187c13c443f8ec61f043c18663010a49941d791bb05720a8a21dc5c3094a169408c843b07b20f4c11b8013043510ee100843f0b19101e1fb8924879316443fb4397880a4e521c6c40104390e261ea8f9e86ff16ec28490f686c71414929436182664d72008c01112010d3600889088697004432a432b802224d2180c011127d0bee008843a82e700440b940cd80220332009c01100250bd600888ba85c7004445a42e1802222ba16cc01111590a3600888a885070044a2542778022229213ac011112d0996008889284b7004444642598022221a124c0110d35091e0088862848b0044636423f8022209208cc011023104460088110835f00440d742318022182a013c011004d086610b8219079608862b88236842730ec39941ff8dd200120edc3ad1c49074e15382ea818734e46ee409f81b616942e1810d11f5004604f80c3080e004204fc889013d070e28580db25ed027e0e180c3002218142fb830d061e10ac21291e7123224bc48e8695013e235c33f83ef054e25cc94b80b120cd070e06180110fa60c341878889124e246449788f9123a0fbc0ced0b310ce05267b392168187004430285f7048e05240ce813d03862224187842b084a1a5404f8973127a32f40618f9a839f139469c84b2838710b40a4419d848e09144c5832c82c336e478c8eed051a371a0a4c247048a262c73281439d820a3c739413b85163c9209bcf351e320a3c77640fb9e3e3c141468dc8818b14f47078edf052a3c2a050c4110b2630a204fc5770af23e6a043c505285901f6373800480ef1b940024065a31e504a030c17f27110046008806113190046030801107ea0fdc1f9842b084e17dc3028695048a3b1c33f88db065624da008c09f062201f430285ff013e1aa4008891d0d4628d2008c09f00fa02847cd857f010e01942c485770c0a17fc3548061048e00442fa805b00ee030c33e86ad018a1a8c4ab40c58b1215fc2bb850709e213442378d5680ef18142fb8247048a1a4c16b850709a613c423784711b610046216801080cb240c47c8065085a01da050c09f010e01f4906820311f20194481409f810e018430285f706121a5404f820311ea32f204fc0610bee18141848695010e01f41238f9b013e0284061867f047223f2061cc7b1a060a2c68e40a1847223e204fc0610bee18141848695085a01dc6be867f1231021e03085f70c0a021c184869500fa226c0ce80a11f36333c65e842d0cfe24e404f8c9e814317dc30283090d2a334465f842d0cfe24e4650809f874a2462043c22100fa226c03086050bfe17dc304905b010e03dc6248c4b1f3502262b2941a810f18142fb82470492091446a842d010e25842c985050b62173ca16882f106624cc7b68783123a31a4040813101620b6c33b8693252e3d9446f40878c0a17fc2fb86a9191e1a4c4ab867d197e32f47cd407d8c1217fc20b841511a6109445182e280ef17fc2fb82471a1a31c414786651aed0046123801104063e6c2bf8d0d18e208dc1468ee11841019630285ff048e091435486a300b63e6c68f8d050516339a02dcc751a420a2c68340599ed63d9c9e991cb19b9015e71189751bd90156868838c8073168c39d40318abe41e2016c6e5237a156c3f1402387120e0c1f2401780be02843a94005802e3a3c0028ebf005a36b401880391d52339474280230eda3f1c801874d20d212b47628deb1da20b5c34c872d19c5008e0028017005a00e424b8ea91b5a3afc011805519e5008e0028017005a00e424b849d1b5a33947428e8f1d7e) (ReplayFast.packedGroup 6 0x20bc23f408b9402022c31b80a108b62eca045ca010eea0d6c0e084190e923aac2e1933b048e3dcc37a80290132139c27180051b5e3b2c74e863d2502017440188091f8e1dc40458311243e135c16880531d8e43bc748477d82da07ca050c0a116511de655c845b15251dd628292048ee719f433f8b888edf2b6c4718ab88ed705ac06e9434877f0efc60d435b86b62fc203ec07d14d9112e22591dc84f31c7478e40d981b209e200bc0d9002d1d6606c88e480130364004475781b21d623a7c0d90fd91d3606c880a8df303643ab46b981b21d3a1adca7b0e9a0d6a27dcf89036d0d6e35c8ad50ede0d6c272c8d90df22c8a1add12d1a7610642de859d0a12129408984e501620cac62386bb0f3e19dc43991dd1efe0134365811920ba05447c983f504c631841ad876a89cb12942de859d0b3631047e88677252e21c43b28ef11f0a055c2728c6f089a09da272c3df07a6098c27d835b1791030e06184e48edf2b545f183cd14011db61e68bac8ed7056c5e447339a7603c4399875b8d461d4633e85031c3e1ad41df83bd1eed1d363a686b90ea22804591918702ae314c37c85550f264d5c5b047518d721d44500850d17c6140c33e8ea306121a623a8ca0122e602c43a8850d25221d6c98b850317591d6e500917301621d448c3875b01ee2eca3adc049253e386c8cb87a921ca0044371887f02f2224490a86a317491d4e7ca929e8ea32c743a58b028e9b0c0435c474b8b2e4e5a399c23915711c2603e8bde8d731ae45f746fd8dba3aca35ed1950de11ae653d87490aba346a35bc5af0b9e20bc3cc88dd15721a945ce469b8a0a1a6a357d36304911a6e46e8b708d2b2fd401e8bcf172a0cd45b34655885a3952323cbb9262e2ca218ecf6719ba1b8c7b593d302fe0e5413d9177063a037a322c55d24ad18ee18b8cd681432cac0508b028c73499c58b46358b62116c0438b708c6703dc207808518d518be4718b028c5b164c68b89c88c4b3ec45ce46218dce2c5a1bdc55d0b260dea2ffd21f050201e411a45f5a196009a2e5c89127f623a22e3c67f122916a691a80111f65099e2d18f99094a1a442c686c1259a44043188fed001e14820a0c5bd08320fe43a38267028215ba2a1cf6d18b514f620c871b0b86101c1cb8f728a3b1e647b680d907e2166c7c282112166051c01987728a2b1f9c1db9400899321fc07887a9253d10de9e98437253d01f637a807c8973348c687446b87ae45da21bc0d90da2017c0af8f97257e21c40a3815d0eca064c623910b0f1d10d63d1887919ba4f4c219c6e302fe22421e2c2fb23090db62b1854e847715541b640d9847617fc2d780d90b2a10dc21a926f105e173c27e81fb1bde15543d188790bea34544859215253e4f4c66e869d086508ee25c80d90bfe165421b843524de20bc43c940f2306232c45e846b0826104445583c5047622e2235c4b901b217fc2ca8437086a07ec2d78def24de20bca07846b119512e62ff85af01b2165421b843503f615746f7446b8b9e13f42aa8542886703c40bf86e306d910c622e84a50a0e4b5a06cc0d90bfd08662d28515040212942df897911a2163408181090a3e009a0cfc4190b8212e460740d991da03642d480d90bea03642e5898f033e08642e38431086648d47d9816501be119474484c91d250db69269030833f03642e5898f080a169c2aa843108663ecc908845d08d6242c0cf851d06da3a22235c5af03fa104c29e846b02fe21e4973854e8c3f193430ec6130cc9186604a8fb301bf034406f80268c2718943118ca68c1711a49f845cb81b2172c2fac5571309172e2e585af0b2610dc21a8d15121607f4209853d0fd61f0c0bf886710f23ec43a0918112ce1b8c448896a8b9703642d4c55d118d150e43c85198e821d0c371869d0a3113861538f788877044c21d40d98bfe03642c985af086e10d46f784310866328c659846d19510dee68b85cc81b303644c284e10bfe23b44c784bd1216150c8f3837b12522514463889d0a0a1744419843f0031150e10c837a89c323b406c8985131e48d47d9927109c212f448544e191da05942ff837b0432034401385a906f608642df84a50a0a11a40be85d0897b170460784191f6648d425cc011046d05c60b88118878b06c40d288aa86f710dc21a81fd0b6237ba12dc0f112f103fe28f81a902d2443a06cc8ed0bfe096c4bb825b01b222742d680ff086210d4280859106f63eca07fc98f01fe172a1bdc0b1097103fe1bd85930b2e25f206cc54304b617d406c923524e2059407f821986f613844c440d981b23bcc2ff40d981b205940b580ff86f6262448580ff12d61bac1e240d986f610dc2198989131e242c4bb85ad01b2085c10c840102fe25142988fbf23bd036605880d50196036425e826512c912f6218843511fe12f448345f584b617fc2fa84e18b2225da07fd25f020a03fc013425b8a86096c270890b18ae181e20c824689c317fc4c781fd0b5a10d421b85931bdd131e20f81110465096e2a184c709c21034208825a8c0b1bf435c425b92d6242c12d89588a8718144634105820a496a1e2c5ad086e10cc58f85431f7a0f1491c46058c0e1812304c59312e23ec225cc4b90b91181e0c286068973349c25c460782fe2f4448546058bfe23b43028433086e16b42988fbd106217342c9898f086610dc2d685311f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc20a83b7096249c4266923502ca02c42d382010e36132c30280df004e029405382790a4216342d585d9179e2d9c7d48b948c0b06848ec92b704f60f6c18f86e31fca4dac18345d98eea13542e788330f0604c40408b6118d241cc13e861c89972ba457c8fa9161912c62018310866f100c04587470b4e02347dc80b11f061c4c1fc8a01066e105c25885a71f063ee40588747066e49c426687090a0a10b437a8005246a05942d38fb907f2080438d84cb18223f6c0f9861918d1132e65384cb1cf21c0475344b1a46a169c100871b236202941f280259822456465385f30049100e045808d246a059493885a71f723e0c38982010e3628040678027096210541db83090342100c16b82d3059e49842e986c3121e1bc4309839500de41cc3ad44b18116169c7dc874701621c4c500848386120cde3d78646811b022c93892350b4e3ee410083f90e3628043d58337244a34ac31586e125d20eec20a83110906094404687db0bd2458c41590b1212a49840a686bf21ea0e62046c5a704021c6c04644838f560cdc04583f90dc24ba41dd83110b4e4894695862b1f72080438d8a010a0a2524046c39723620234052916a866f1eac045923514021d1c19b8a8116ce2e541d7803d22f218145e7433794021414389808b0b5e280491a85a71f7202c43a387ab0f3e12c43b9833701a2120c8bc85d914c628ec52586558756181612786548bb3105c05885d9085a0c722ecc77f105a04c42e780850031120e20b85a704021c6c17a83170766131413d91d920fa445219bca010e261eac3b9808b246a169c7dc80b10e8e1e7c258841702ae08041fc871b23621764052882d105e20cc1f284c51ece1f1c3ec87830ec60c4c0988793066e298c51d8a750d02035a19bd265169e120c66e83ad07ce181419b479f8dea1c242d780050c4214143cf85d10b9e00643018a6d0cc61c1c37f9004896312c428286468f6f23cca1047af8dea0014310878f0a0a304a3d5c08b1dea022c7b285a71f721c4c50087470eea0c24258c4b10c8d1e7e41688331ed63d9c3c181310f3e460c536479f9ff202145aa44b181621d6c3cf80e30ee6304c52c855d09611e7e2ec876d1066304c3c1926514b11e4e5258085166d1e4634e8d0a8f1713f488087748ef3010c65b477394562be45749421087e20ca00ec01d029a44ea3b6cb1d0b2218ba3adcae9262e2d0a399d17710591c4e04586f78b4e1c6c363c4190d37446c9388244899b48dc2668ca68cd736cc5f742458b864494122463da69a477231ac0050dce2f6a318cdb31a3517661e485d10aba29d22a8c0dd004d1396282894889ab16445f144cf8cc646ec9b3871280131e4400444bf81761a04160435b8b2a164456740e181c2099a0f9c6e716a907961c586c70ded022e5f884e503ca133c04586350aa207cc2be8af915d20cd458643198be6445a0f9c41706b60fcc1dc922103e602c418c86cb1b490c662ce82092742039425383190a261344a1583550b76317a18cc67703f24a5c1ac887102ae1d947c241f3897e1b2c8448f7f10e21d947c2815703e6178426a8d370c6221720f9c1f71ca20c5c18c81f2897f12fc62041f383e607dc03681be897f167433b9381252e21c43b284bf1f0a055c1ac8d37275e19ac26944bf8b3a176425f4635899e0824500855101d61a64104863d0ee637922a8c30903c9139611c81e583ca133c045855109c916f637a878f0009154604581e506b616f4195c5650a5d0b86075863d1bd907962678a0103ca18d42818bad262e2c720f2c08b08320d6c26782090aa246742cd8a0103ca18f434c87731d8a1e3c8cf878a83cb022c1ad82e1225a0cac0f28625885a30fa195c41901160d6c1238a011a7603c434d919d243e133c312832b0e65189631286dd1efe219c7b3875b175a09845ea475b87e202e47c78e01052637ea170c3f51a7610641dc824705c24af412f843d17f60b6c399c0410aca07da34dcb430eb62d6a31ac3f10c6a4c5c3b646359606474c58e44cf81160d6c38c8a010c6a1a6c5678309155e2a8c1f784ce8c6b022c1ad86350e33167404446358116280431a869b15722b3c54980f70eb51a6e045835b0d2b1684044463586021ccc56744bf897e317a312c6d11791101e7c58265a0ca2102113c0df1f750556067857304ea09940aa408b8116280411383090d29089e5008505061208e459185b10b26173c4178f6d0c222e3a0c6c5930b9e3f048ef41898dea4d94002408b81160d6c2038a01031200f45dc8251179e1b44113818d1729089e84982a7119e2b6a0c6ca01007a2f3c3688b29177203dc2078f6515b63e5c95f886710da055c7b58761044e05fc0c683b703e62d9c2aa866307561c620c6cbb917be0e8421692b916cd062650081890c6a2c0c57c82a721261844549886f1f761f2c058884083130fd40e08a011eca1de45918189076e14142c985b108b6173c4178f6d0c7618920c4c5050b2616c422d85cf12ba2e94417840b0f421e647b69327031a06247cb87588c2f0a746e04407940218dc1ad8a010b261d2466884070ede185c849869a8c2f1064123800f0b8608dc99d83f501c210bc6f686171b5e04a42838eaa859b0b1416683e48f1f1b9ca1f478b8dce2f523b3c571234918f631e80bb01722aba31ecb89016e2b3a23fc5b10ece24c2050d3770f32) (ReplayFast.packedGroup 6 0x13f4216825709be03c422e85bf0b8a17b421283f5040606a411b926305021d2425e85c50e9205fc29181d50ba220e441680b11ece20640e8825f096214e4398872f269512c673d84b11d29095e22e8c0f02ea017412b85d089630e9c258454591ba1e82272d0ed0e7511562d785cf04af20b47b58f670f6250949e992150dc613920eac55d147107462e888310f2a201421c81d482eb202c7b2808f8b220064572405d8aba1eba01dc49b092a189c807402b807600ac035805d08ba16fc216808f04ae3454055850503a245540ba425780d60174894850502eb39ac8388e78811f10b401d802b00d6020402e80f108ba16fc29181751a2a02ac2828e931cd6199c73c908b011e0d7c847800482eb01ac04e9129008e010c2828efa805700ec02e842d02ea00ac28287ec82eb11742df8d150ac6126c96d884b0c4e403c055405d8b7e487c931881080571094216803b0b8a141422e85bf0a463a4c6d08e7900ba115440188091fd61ef43b8860d1c4e1d2401582371c8e20444118e6a80570adc008814b0b52377c015817702ea0c8c12f82571cb500ee607845d09ea25e41fa84f30ac6192c248881d00da15149a4935d225210b480f911505b6141401d481d88ba337c40e464b87ea17143258d8a903b1fec3fb481ba27a49da325c45d206a337c4bc85bf0c961d2240cc88f146120469498df500ea02aa407c5f31f5911fe2d789230b9e20bc7b6880f24622d1c23f8aec901f2cf423f8ae29017165400c8a86900b0e9c1d68b489003168c34892e2807700ec8ed47ff8cae43fa377c6ef07291ff666e8a208cdf19bc27547919f4214643c8936e8d0f11742a7891f211e342a325c30309ea1a1c3dd864b092d1fee2df830309ea40d42a986ef0f751fde2df84f5206a423c2a9430388ba0c0a017c1ab005d13ce2df84f509e642bc25491ec835316fc11b81a90231089611287f58fea0a4c99247f59cbe0a2c7374617808e410a09dc2931ce504de09b813b05260a6476f44af895e185c6e382951e3104ee09d8f0a825336bc6f681291d5507467508e79052639aa0dec1bd1b26367c0e88da28143141405047ed9cf236841488e6a8fd71ec420986b68f432c043d08ba28fbf3ab41498e6c8143489c3d8847f15362d1c0508b3e8fbb08147f447c38b26164453c42819faa487c8e2828124664be23ddc66f0d511ec646e8ae08f5f28c423f8a1c8d93161436483e4815f009c2a880ae8f574bb4839929304c60b1401185528f3f098c1fa82c522951e4e0d586fb00451e2e2b1891e8f0b13fc46e47758d3a4fca3b9c1e11b5d034e069834c8edf238c57f476d88620bf44bc42e38b460b8a3b4c505271518fe2808acc88a713244af430582ee1c04718406388aa40b422980631ce618fc71183051d951d6e46e89e88e2708149c747098a0a3aaa380c9b7134a056c4f846b78b62307a22dcb4115ce116c5b241998346066435b46c3a24e329a35fc1b30356009a35bc5511f651ab6078852489cb05fc27246938aba2692347c6dd20363b3a344c68f0d1208c2342c5931409185e30b84ae8ccf253c2e84647a58a1a4a317c2632661186e2b9851f117d184e2e88785026118162ba80ae8bb3010c4bf45ab9a164fc20c4c1a30311154606785508a3316fc9f8907d0a91139634e90fe8993132428c44cb8b7e153c9f886e30b06465c92480f1105a215c97a438d880215cc28f838d043603740bc44b1a11639b2241c3d726c21bea201c5c1083e3dcc11b81a902210f1e2c88b1a866f158c8d142798dce0f1a0c4c199004d05c62b18027069a48f207fc0ff02e103b63739047230502d61848a01011a00240458c2d0b8a1dd41ad88dd17650026046808b14021d1c00480b5172a2b6c05b80ed172a00f45e78709076e2d9c331824f075639f472a91b91bb503b6500808b0e8e02d40048b95011a2b6c05b83ed150200f45e7815b04161e5c3cd8f670fa21e0c3e5870901da2ca490a8b6724ca1ab406b40ed882a08e45ca80ed177102d6004808d016a2802076c86b03a502d656a85050b5e494c5c740098612022c3a3808d1402002405a87092676191a05ac42d01161d1c500808d00122a0456d803d179e0eb40ad87090c8e2ee43518e251d0221446318b67072a02146118d9e801302d40c480ed0a0a16bc2ca83b7082a0d7c0e082790b9e002499d862e84f34ca418b85af04f218ba076cab915461a8c44785050ed102d63a383f90312105407683b3016903b62018505066d02d620185950e360c5c05a80ed0b5e18bc2d186910ace19ac13c8cb505a61e2a05ac3170646165415b871b0e42080c86f82d305920b1421e83550ace19ac0ab872f1d5e39746f0878b0c3602d405c938b04ba20bc3d88799108e083c34283bd0cce3872201cab9142e064e44785050325062637a81890b2a0014471878e83273834a1040098b2a20b44178f6b0f324a7c49880f501e625745ce93d3281a051c0c9815d001109e639985ce81db191c2d7877506b61db42e7876f04f220b44178f6b1ece1e644988c4d173a460c0768ba4866f165435b88dd14b109e646e8bac811b022c13c8d2b0b4e48940468f830e26280419b8403128e454a201c08b04f23bd219bcd2b0b4e48947c18251066e13948a9433787f245bc2d38fb90162120a13cca0101160fe4389808d0b4e3e0c7dc87470806)) (q (ReplayFast.packedGroup 6 0x266405784110d4615747b293451c31031693384ff13e9030e01589d30d2617143a485bf07ea10b421280c5210a095c061849101ea0892061c2570e364bb46348f2f090a0b4416282cf100218a427888810e76030c9cc86650b16499c2fd90ed13e9031673d8e6d018a0a446d140f5a25201ac036881c818b117473d81d11cda13cc1459353008a3972057c9cb13a202ae2c88784814310a43ff828480eb1a8c63c40638d6e015e46e89be8087117466f8042809b058c32b804388ba16fc0b18303206a1eea01dd0350cde13d2015c309005500d622e803a805700ac28380ae8057013401583f50b7e015c078806300d6117401a8d15203a047c0558207091e02848b7921f018a3b0409d8e86806b015c031845d00d6013401583f5013a44a478a80430832498c21783bb006a124424792ef215e193403a403580ae018c035809d1e2a106401583f5225210bc93183bb06460d8401a40758de64cdc8ae40359d82399430a803480c7018c03a80572182345478a80f1005603fa03ac0631a2a015c078802b07ea031403a83b7243e3b046d782951ce501d678a84af1802487c03a878d252646bc3c9836c80c7015c078802b00c6430407a8f1501ff333c6d78e73018a0a4426b8e87058a41442108344818b141406240f580c6117402b90c100560fd415b841924c606a421783bb00520c8c12f8e731d3a135c77c8e6480c7015c01583f500c603fc81c8ccf1b5e427407a40ff80ae00ac1fa82b70832498c0d4842f243e00a41dd825f065a3b045be8e6508ba08f477b8e9c80c7015c01583f50402018c05784fd01eb03c46688daf1d82075414a829d1ce63a1c90f82ff06e9031604787ea815f00ac3844063a426498c07f83ba80af013401585bf07ea4f7c2c1857500ae117427a848f09164fc42a48289218e193439b86650be618a43798c730702058422d4057809a4f7c255858300ae018c04c81890f15018e02b804d27be160c01585bf07ea020c22e84f5091a4fc42a48c0f26b210541c0842e80af01349ef85890b16160c01583f5181e058c27e84dd02ea015c16782c70b7e0314140837507161eaa026c06309de139c1fa804d1a2a3c54057806b203a412c07a900f088230da07ac563092603ce82a844e81430edc1dc842103c20282057c06309ce13bc026803b8ac600ea026cf2f00c613bc27380f1009a020403580af0139013603184ef09ce415402640af808e124c2aa85050ccd01360158497089e0134094409581ea03cc37c4063812a345482a900f024a018c16780e71f0202ba092d055201e423404a8d1500560fd43b5916f1dea1b641408f8d04d202ba050c6c90f15025682a900f012a018c16780e71f020282031d055201e018c20c841508420a040158e871c463b047398ded08ba0a4c092817480c7415401583f500c610bc6678e231bda0ce41348123008a36ba031d055201e423403183f505b61ee4050cc0f015d025682a900f0b7e4cf404a84150502028416780ae814316fc99e80a0812b16fc99e820120aa403c846806300560fd404a82cf05ae4784057828118fa0dd41c584c50db62642057c02b1cca050c22e850502e902562df933d0402415480783f5012a478416d826307ca04bc057813785024a4c1c2838309c904be41e9434815f080413183e5211a41540578317068221a44c840af84d20114257845a812b3bd41b3406387ae018c16382ad07b600ac1fa842f1bda388c0918daf03ce0784917834c80c70b1416482c7055e00ac275809506464154354900f0ca623a476380350c1e3b0201ac2b70a4637b4732803508ba097474e87ad201a018a050c02b1f7237b471185730606048c6d79349091a247a04ac2c505920abc01583f520aa1aa480784670ca602bc60780951cca050c0504095858a0b1c15683d707b60fd404a8399036606ac10b935f004e014424b832d09fa11fa04ac5bf058a0b1c01583f5077604bc04a850508fd04be2a785492102186a057d2610e6902560b08491026d00ae184802a80bb09f4377402b80ba345404a90e51e2a00ac07885070ac613f41fa85c5085a10942f6884b250a3fec82583e50e9207547d99373271620cc3c1812f010207d40fb81a502f60cfc1408c68812b117402e856307ea10b42128199034a33840fa878b09624da402180950b06147c37d80af02f5066601584fd00ba34542e287490a0e158c343817f03324dcc2a2417582ea11520eac1750fd501762e2802b0bda1094216805d03aa1d24125921f281601d43c69263050a3c547fd85ef013a131413490728497117421683f504ae092c039806b0c16153c63492ed0ae6431c168873a849710b412b84df09ce0fd494285ab18d24bb416882c50c521e7c33a8665049617ec83d85730e760d0436f45ab891e44a411241d580ba11742e2802b0bda109421683f503aa0a0422384b1091a122c83982c509ca33c41c544e5850243fc8958f8120aa4512258c5bf0a9e152c2d583850cb6161c8eb4447850211742df828900f23e047918d0b27be15242c5848d0f5507562e2874908ba16fc2f68425085a0fd412b81d50d0e153c2a585ab071e1bb42b985871ade41541ed84e483ab095c607845d02fe075212bc48d09164bb20eac79103a339ec73687df0522111a02ec02b09fa095c07881d102ea01742e8882d1ed64a7c3d841d18056) (ReplayFast.packedGroup 6 0x27142ae80870a0a2c842e8849f87322b92037c3830aba127c27e8505273201ba254c5af0706018c09684a9151e2bd432289c489530e0c2ae849f09fa14149a2806e893f10842e8448d93923f04308447f825a29ca21bcf9710ce3dac21b406f882601ba0c1c1831555119e7b68b8d155648c431d8b74825b013411c804d08ce04b42c885af0706018c4cb8a1f0a02494c50583f708fe28bc2d391b105623e841a08129144911fe233812d00c6287c34089970a0216bc9298a0b0b2239a430883ef108615544338f7107863d9c34e87410dc6117483d8d0b0ae64692233c4ff0b2216c4227c4210b9d0e1638993ea831b14040c6412d870a113c28088330ec61e0c417880d0b2204b4026838300c620cc3c187c10ec620c43ca87610842113c28082dd08a9116e16e850108aa38548178a8688ab501c06c8ade889f108441987630706018c223c9bd09fe1a048dd89ba825b02ec34084bb025a1ad424f8774873320c43b088330ec646ec33183af0cee0e62210c06110590f5e9e18178878b106c8144107935a03044de41018202041c01343998966329a1c2c5af1a1d0e0e186804c87031d8c8dd437d89fe0dd634091ba86db16bc1b0c4ff1cd10d3e34084ff06961f348f1434b8b22204c3f891f6868348d438d83f70402105411d87dd27d506662d78c590e79049670a80c126f103d62089300809b06649cf804d01ea06644f3850500c62db42e285af010e173c9298bb1105a2ad425e8f6b1ece1dbc94f93d319ba4854078817f0dc61a749ef8125210a49320ccc04d14e6066407a819327310c162ca93450c7e1eda0ccc04d033229ca16bc505177a18420ccc04d01ea27ec2ae85af0b9a20b47b592c11636498c9338bd283073bc45ba4175900e1d3207ac04d17561f4c07a83c7009a29cc026888f0d4621fc9b787a902fe060c94f80f103322f4a07ac4110fa6013407a8163144d03d644788dd10fe13f43d4881301e904de2088162809b13fc02640f58b62103c116822b0b9a03c40bf82d680df01bc2d780f4809b01340ba834b060a02ec09b8a5d0d0216442ae9421107220bc6a380f1101a1a7425d849f27bd04de2c88136860b0d2c0ba8305009a0d044f6434b82ea0c140318b6e868b15745244341a3be21c440986930ba10ce605d9288860b013428785c50e923aaa030c45d00c10bfe28793bc85af15549de42c98cfa1a0452742ad8cfa1a0457e42858aba295a07ac5551f42149420984c880af0c3c05a404d89fe11742c885af0b9e20b403080f51f42164422e85af0b9e20b4030804d00ae018c0ba82ac81eb013403184bd01ea157414240619ece3dac2df924927a6018466e42ad8b2216bc2e785bf024a0b2457741258b5e173c4168f6b0b7e4924a1293d300c3160c03040f58b2216bc2e7882f0f320134031845d0b7e12f40ba80f5055a2dbc340812485931a0405d8125824a351a144c6810176352a092c69d024906be078933c809b013427f8288809b13fc2d7850f0b22173c41681af0fa60c3c21682af195e49c47d987b1289a04f402687ec855f16442d788dd15de12e454540f581ea26ca156c2ad017202ec55442ada50626ca145c41114410a262878eaa850b295c50a875d149103b620680ec8503003c1e2426b82d614d2061d08d018509a61d7880484bb0d3c317425780961332125c3b90ef908f63e9853c8477105426241ff8a4607fa05ac063016907ae035836083cf16142bd402b824200aa0f0c3ed125507560788f7882c71a8c0d5404382c6010c329890483a3018c4ed41b38b6221e43d1882f19ba48549e9929f0b9a1b8c34e817f01e208ea0d7c41308ba16fc7b58f67045a08ac078817f02c640d434e93190aa501be61a8e1901e201ba0d5c55d1c3106a60bf80f1033311742878cdf0ff505d62c888dc8287051c00b413b8a1e058a09bc18d23be1a0c2b6917c825f06bc11b41298b5e07aa092c82f248e20ca07fc6a313cd03d670a89d681a73dcc1eb860511f50076254801c809f09ac027804b12fd031602085d8818741541a540638612018a037c69d02c5018e01580ff07ea01bc031916f050200ac7398d1513a611742b180c31d82271c149829509961dcc74340638b7e01bc2e287490e3611742b180c500c612944bd8f990b4610c428390cd0e264384069849a818b0fd414084150189018e0159399018601bc68a89d30ac611742168225227a271c24984130a3213f44b48062818b069414092930962363c2a740c380de158c22e85bf1e5e018c057c78b0a920694999406388ba01bc68a802b0b06342c97780f109fa015c209806281431054684406f80de00ac1fa80af0502105421780a107660e3418240af80de00ac1fa80c5185a4e6434980af0186105477a842f07660c12062c06f00560fd4342869313a6030c20a842f07661a3a061c06f1d6e0314755825701860eea062c02b00de03142188f2f1d82050c3588e6505a23b1a061cccf091a108419c84d681430a042df929321f60df42a9406f885a00ac06180f525260fd41409263024a01bc80f934f0142111c27a412580561a4c21680c301ea17143a4812502524304328848b008504a614092630b7e1094216871b07ea41cc16882c519e21e7c1c584c5026e1eac78a857321a61cea092ce7b1b460a7414b8ead1cba18a485140ffa68a3d949cc40f59396))) (q (q (ReplayFast.packedGroup 6 0x3b2a1dfc99d079a283a1adc309059219f42cb830f06b645cc05889a5233e295a1adc2eb141e4c5c4ca42eb879a0baa182c7d314150bae2db867d07e214a435d92fd10ce21c405f88b71ed61d949e9929f02863e12164ca79060a0bac34c8a4f05920d6c4d583818a061434751435b861a2974351875d1d86286c82a91731dc610b4807813d20e628fa175ca79061e26ac1c08a2f060234ec50d80f106b608e452e8c390efe1e043e88799077e0baa1c0c9ab262e0c2452e435b816202e43ce8a1a860b0c141ad89ab14f20c241c08a5c886702e461c8f6118990e063518503262e28bc69d8eab09ce3b2a1adc30f060b29e434c82c91d8d0b0e0a3875884ab4f4c0a1929e83af14144f34183959a056c5e041058ab216bc20686eb070215ac62740fd809a03f40c181d7020a11fc20c824517aa0d6c25a4105820a075c20c8183048a03f42ac85af0fa609542b58595268a0c1455a85050dca174441688170fae14ca12ac0fd0fa615642d784b3105a20cc4188f670f061f043b187950ec2223c12a8acd13f6495c5c3425581fa0c244f3850501b22cfa082c04d01fa075c2e282c3011a0414186855d04a90b0e567835b0b5e15742e6882d1ece223c5d6830d0612280492b8b8883af060c0eb84330585119e28289c4886713342194181875e0602219c55901fa0e0c259882d1ece223c57f830d138a141424f42c383ae03f40268b1d0aba1354026808d01fa135c9ff41d781fa075c25d83831635075e07e85af009a0d6c16141ab9f4618420c1cef3009a03f40d58433096620b47b38cd30306223c11c8ba0830706ac07e804d086612cc4168f670306223c11c8bb08307060c0d580fd009a10cc25988310f2a20bc7b6882d1ece15642e2888f0c2212fc233861103ae08e45b641d786122e644f38b3f010a0ea40eb44bf861e1372233c3b31141060e02680fd035610cc259882d1ece334c4178f6d03062b145ec8f8b111e2dfc1848ba0830703f402681ab086612cc4178799105a3d9c272818315a6131444783091761060e07e84b3105e3db44168f67111e1844259882f03060fcc1d9831708ce0c2466b8ab4830712cc41787990b5e060c25f8ced06122e62272c4b3105a3d9c272888f061a2ec2272c4b3105e3db44168f67061e223c30884dd861a2db2219c7d3011506ae07e85af009a06ac2b5859322122fac0c287ef0ab24dbc3d28f6b0d3a1a8c7de882d176214c42e8845109fa141427a810f21f906ae0d5838301fa2c6a0d5c04d01fa10cc58e8413011a06ac26bc30d0d462eb2219d22701fa135c219838309662c84416882f1ece3db44478f8b15fe0c2457a44d7a44e16bc07e804d05872b3c1618b1c8817102c3748738899b4dfc1e3438199a6061c1c044cb87e63422262cb8d248a27fa25fcad30c122af225dc59526fe2a3a219c383151d0b0e209855d24ce33b462782c317aa10cc5e144b38b5a252a258c1351f6512a61d9864288b70ecc88e42e1809a02341704455877a306a21ec5c50c610b16162843c888f0ac41e242afa09a0e4c0bc4289878612fa122c71b0b4e1a6a07ec0fd05120abc38d85a70d8e0914223804d011a16441c183c9105a3d9c98291bd077a0f0c1e488310ec21e5441987630f821e0c41787c70a0212fc22a4447848a0f244168f6710621d843ca88330ec61f043c185010b2201340469305009a02341c18559061203643d84245809a02342ac859107060abc122823d009a1644046855907060abc12285af0b9a20cc3b18446848b169c38d9271246a116c20c824488b716bc2c884ff0b9220b47b3888f061226fa1c0c6eb23a9075e0ec81d702ae05fc2fb42af809a02342ac804d0b8a1d2468d428981fa13fc22d82af09520e0425485910b5e15642e684b1105e1f1c4168f67051246f2258c5910b5e15642e688310ec21e5441987630f821e0c46e80d9153112a62c885af0ab2173441784a913621a044198763237626ba254c7991c2a27721c0c5910b5e15641c085cc855f13fc157823908b612a42c883090eb512a62d785590b22172441887610f2a20cc3b187c10f0620b47b38381260a036454d4381905a3d9c41787990701116e02682e0855f16bc2c8804d05c215641c185cd105e20cc41887990f061f043b187950ec212a495a850108b60aba254c04d05c216441c184ff11ba12861848b008703306c1de91bc85c3280400480b505c10dd615a82cb0d85095e1c0883281fb12a43e980fc84ab0c3c2b38eb70e923ecc91a834101960ad4165828d0d8503f62d7804d01fa343c4168f6b08fe13fc2c888dd0b5e01341868ba51ff22c0a07ec04d061a03f20c0c6e5175d03f62d78d0f10661d8c27f859111ba0c3c07e838315de0dd43d840fd8b5e343c417880d105a3d9c7b584ff0b2223740908b0312ba2dc494f8cdd27a61a04a16805f0dc605fc0c08bbb11223ecc12b8b9d016212ec25080fd0ef61ae412a850f1cb512a63e9804d096213fc25444b18b5e12c42ae85910c721644a0f8ac909fe237425c8ba506122e0a258c5af0966157425844b38b222a4c27f88dd09722c0c1858af8896316442e6882d1ece3dac9e98cdd02fe1b8c44884ff11ba0c345ce8d11157112a62c88383061a0c3c157447f8dea01da1c1c41312d904b62ad806f8dca49ca026c47f009a08e41c18063025a16bc254806f15ea) (ReplayFast.packedGroup 6 0x168c21a8799062e2b5c1f689730162324c8a6426d84da10d43cc834282d300bc0b4826f061a2c12137cb0f15d6198c12783ab06de0edc58c826f053e09cc3df4169861a05a417391e70a6a104c1ba83ed07022efc1b58b9e87030dbc8f742e78a6a05a401783f90e360b9c15e8201246a3ecc212802501960f94165c2b50596174a0b4c02f082a0edc0b491e703fa0dd41f684b106de0e045cf44b183fa2d141c0c4130b6e0a9c35192170d564dbc43e831302fe1f541c0437595820dbc552416982d20b9e173853106df093c1d5866306dd09b6136853082d348d47d985fd0962111409f813d08c213d47978496805f2e44592830d005e05a427384130e360dd42d192910b6e2e9c9bf82a70d4613ac5ef437586ea169c17592910b6e2f5c5d3868126fe0a9c35188751ef22f7c9b784fd01e211a40bf87f689cf104c00e8a6f14b6479c50c83ed06d71a8c15385b703fa09849b786ab10fa0dac8cd4169861a00bc38d81690b46139c9bf84ee89cf2994537874514b50dd6948835986b22f5a0b4c535003a00bc0b482e70a620ea4273826c82d3013c9488269177e3e9c5ab402f861a00bc0b4837526fe168c38d84ef8b6e2ed42778bee8a3316dc55d84ef15b50dd62db841314b60a9c351936f0e8606a60bf887d18fe1f5486d4169805e05a400e937f086a1e640d483439c2a2f920d4c5b715762b6c15386a326de06a47bc426d95762b440edc6a30cc60d0a0b4c3b3062e1c6c10085a7047648d47d9892d0ce205a47f382cb027e04f46fb86d70bf219948398dbd180d00be18682bd0a7a168c1ba8a7d04da16dc0bb81db005e2e7c15386a30a323de229ec37514fa0af417381db82ee0bb421681da85cf2f145cf875d158109b6209841503fa14f415386a3242e4dbc43c887d02fe06143ea8bcf05ce4fbc15e826d062610b41c74375861a3ecc06583748a7b4dfc5dc43759f660dd41a04535885a0af2298cb45154a1d745ae45258ab619aa273c15b049e139c712451f849e2baa272c4a509c91466078832089e703c464b44ef8d460a9c275cf7901e212942df84e58e260c862df850b064241b4061846909c9139e8bc8e5489cb033488044df8d160b8a1acc3591595013e20285a723d2013a08bc09b022d1376372918d2609085637a82150009135e1f6891484f31a8c13c826089ab1cb49c0446b87b611aa266c01303e913160b3816f004d12fe2d38f8323c2454c6954359970a1d745d3424386b21cb483042418482090c3f344bb8d3a12ce28684b2859316e438d859f096a0b242b7428b88260a2a12ad173069234bc31587470b3e0fe438d91b10cb21a5c05280a70c0219a412a44b58b3e1d1c2f344b388ba2204018449f87e20fbc506446387da03042db891487fb3da48bd43cf919a46f21e2c55f09250e1e8468520870347fc17341b18a0606c21b3c6a31a7904be2e0812e84f321f43ea887b0fc209e21add30704590c163728a4a85eb0f3c15891b085d70ff482f816905f60872092c3ed054e0492049d29301e2258a00ec2eb05ea00741848a5a803b0bac00e8093135200f45328a77262e28b420c85c3048a3dcc50c80f108650bd61758093135200f45328a770a06293434080bb147a035e8dd885501ad024e3e982eb14ee024c50c82f5061e293217ac75d05e9024e1758a2d05d600747d980cb016229dc8d98a4d0b4e024c17ac30d14b5024e20985b70d020a9c90b86a3122a3de443e936f07ce03c43ea817f14ca0b9c17a826d0126118a175cc2b00390b2626f853884ab09541809173040216ec8fe858d18164f0c94e92070a4109561008417061a10bc9eb91a521ea0c1a0d8d00b0ad2467a0b9c76302171a8c35940bf8a1a157c96d405b893a193c24a401d80b600743a4405b803a29dc542867d278e0074128830f13510076164805b0d320074523867f197a02fc08589a32402284c2d0917307ee0c048d88cbf144e029421693171cfe295451b8335074a297c1e28a68821719fc1f7810b142645cc18080b1144e16dc48a830d14a9042e1868a55074628da05fd087148d007602d8699059244bc164805b0d32007405f917306024f5c08591df10de1d8c33e8173132e140c8dd8a1c82e7477c43787cb10ce3d9c1f780b10cfa33742168837057e39fc6d38705052e3e3c4cc410b8cfa0e044cd40bf8cfa06c200ec67d197a32fc05f85a122e6461c1fb830101620c3452483ef23be219c4378f6b1ece1f2c8f18a210ffa4f4c94f941323024854371817f01e22964529869d0a220d7492084151122490c00e8172817f02fc50691df10ce3d9c1868a0f242e0c1205fc67d0a521b1435d80bf10ce21c47b587651f0a042c17587d3143d042e458812105ba042c12a8a1e836303ac6f281b1017602e450641b1932a03044cd405b87ea0c3c0d8835b144e080c20c8d3b225a03c41b3849f14aa1a8c2168a370966498c53a85b30dca3de400282a5223221441c3805b07c912ce51b8a5514d2487c987449f86b608e4513436783620c3c1ad8a270612295469d86a306ce3b2c2738eab0d620efe7978ec086b7268c184931714a906c6164867d0b2e0c3c184835b036245cc18080b1132e467c51041b185920c3c1ad8309077e1a8c0d883cd0ea2282c0788d3a836326544cb83f10a5244b497e88670b663d9c5008261036226821b3cec706ce)) (q (ReplayFast.packedGroup 6 0x5c60b78103099904160828171001a2c040c6830f0b620ee42c982cd156e0fc45b7861110e21d94409820f0b9a026c8f942cd8e4217140b6943501aa1d24648418d801a04140b88b01031a02d42c9940f105a3dac1d8882f07720fcc1de82cd156d0ef666b831717450b365d18f830aee05b410083b907e6105418b82cd0c850636006810502e22c045b785b113d206345d58e3f156e49646dd92570f2e1bfc9be42c38ac6322a02fc05f0586083a0b8c105001a2c045db83bd0aae2ecc2d89211079615541dc9091191605bc22e850f02e2040c4af43cb8aae02d455b89e906c62dba1ded211048616c42e6882d1ed6104c9338c4f27a61b8c0bf889117450e160c8840a820b04145cd4371894a0a162df838484331c6c10c41c38cee070a0cfcc5928250416006819f144204141458371141e16541ba8a59009a0a149ff84f318690dc68f3804d273e0dd452c419f820a2c0407e91e70b6215740cf8415062e0ecc55b859505af1ccc2e6419f8aba0b5c2ca819e85af4a445594275882a0c5c0d5c3b322ed067ea0f8ba2820b04140cf8063016a12c42d682670b9a20b47b394131601067e0cf85b104ea157494881ab082a0c5c1d99177105a27242e8850513d909d64ce8a41010e2972133c593176d06ae5d4848d16d5067e5838a21137e0b5c577410596021c6c2e28105033e018c2b384b10b7a32d420a8317076608ec16293db20ae4c2a0cfc5b1050a06ac0cf85cd0487165455b419f882616c4416882f1ed63d9c3cc89e10e824f4c371817f11222acc5b5925913c9041652b8285020a174428289e8820b2c04100871b105a3dac4f08ba3076611ac11d400d801a067c082423d8dd2090a0cfcd1502534cec2de41058fa6003408289e30a0a29442ae9421106620c43c187c10ec61e543b080d9167904160068105009a03f452a8a59133a164427f85ad0aae04a42e48a53105a20bc1d98f670f3213ac8de8455141d04161f98203020a26742d785050876283c2ca92530b9e2904416882f00c602d47b3879906ea460c1de8a53041e08442e183170766055c0588cd70c8629741318266820b067c258823d1eca27a42588069016a20bc3cc882d1ece0fcc55b8595020a0c5c1d98cd7237a0ef41088bb70162168c34890e0820b04145d1423d93d2067c13a8069105e1e641b88ab6833f27a42ae8063047a0fcc0cf8ab686e349645b7427584920f2c2de423d8b5e495c5b741ab933a283c92b8a40833317ec1b8400d8fa60c4405a800d00c64cec23f4163817202dc5ba400d801a058c0cc80b503564d140cd41ab8332141444788e310fe1654409942114210666031808d047a06ac7b285570dca14143518a5f0b22066211ec99f03573d9407e4163801a06ac208823d133e4d140b1423d8b5e064c5218363142106ae11e800d0a3214040d58137a68a04da0d5c50104ea06aa16bc55d05ad146600683f709ce023428c8a670aae1b942c992728a3310ec07e4501933e290c5339093142110ee2e183f70fe610ec99e42818be20ad2121c3a52391060677f8c68801b1f4c0c0800d0832488468a806f0011003614084192442345400483b90406171418893290bfe1d24982887b0ec2155c30385c3001a05bc95e825f01c21b2c121939d154230cc6d844efa44217143a44281883248842e292110e9106063e9828109de060437b8a1489df060407e85a308321c6c27781930aba223c43e887f0faa204c2e884fd0b8612947b98f9301e204640e9844d1a8226c2277c18101fa3d9411e44eb88320fcc2e1933d046e4d84089828d286a513c32192ea83030fcc0c084eb009a067c50a44eb811628546d984eb134a1f0c2d7930510fe204c1c085c889d7106435744e7833e01321e5c4190766456c92d418181fa0f2c0d5806301161564982887b10fe1d844098069030226ba0d5c8f30c0626e44d881ab111d067e2d2911b033e08721e5cf6506210a063e9828101fa26942d7804d00de02d453a8a4b0a02494a0d7c1af18710a0614084110b2a36cc1e5428180c6165414088e313b90f2e3518e1885030a9c2d7897903ab1a8c0ea42758b2a238a037c5570b2a01ba0cdc55700dd043608685c318aa25941e5819503360bec14080d304e913762d786a30d02483a258ca570ab22eca239c55d142910d670a8a4a8727155c56a40e18e3603821c0c50114e50dd6a0793851059078615381e0864b334c4fb42bd8da21c5442c885b102e3db4192429b87ee4aca14cc02f0e920af20cbc19707250a56786842d1dcd0a4e007800b037d0a4614a829105260a746df42919e420a446e5429786ea0a6c14b82991b950a6e6e2829b1e610dd67738f07053a36da14acf311b8a0a5478b436f80f606da1b5cafb0a3e2c3a1acc14b204d0d0e9498db0805f0c3c01743218382149218dce5103dd0b9e2cc8472853f05dc712427387660c5c9c6866521461934474426f9dca3cbc77440f581ea21e2136c3ed243900be3e9802e805b0ebc331802c82d3156c26e402f805e2e4209dce7d1e5e2482017cb25061a05a401783b904da085484885230b6e484409d85a3191a0ffc38d851907da09bc28583210206042409a84c5004e4004029835284df0c4c18d86ab174e2d1433183a50dce39f49a8800482770d6410a86e7000a465c84780f1027509b61dc83ff24220c5c8b784d504da) (q (ReplayFast.packedGroup 6 0x4120e8c323001e015c0d18104835716540d1c40f06e9017e43388711ed61d941158f6b03fa08b4120805e831b07dc0f78555259505be2c98b9282db155c5c7400f861a003a0b3c08715b102062d88086801f03340b78081001e48440b38557031a28020b3c081001e05bc9a280cd0e360ffc0b3926713ed005e9e98017253d0206066816f24220334007816d010206342d881318aae0e4c1b18b8e8103003c040823915ee2a4405b92590f361e0c282813082db03340b79211019a05b48488189001d05b6066816f07fe05b41dc8069082e245c004842e82cf0c5c1da816682db003c040823909ca068c0b681ab152602dc2828612835716b4a07925710622a1c54687610479068e11c8af915be503c418876102da08f4579416d819a003c2e2816d0bda33420c6d091031302641a68115047e25e4075416f882e13bc066416d87720fcc18b81678302394202ac3391b6a2bd2007c0cd077208e406685c503a207d40fb816702de01540b687490e360ffc0c0800f0346099485a85ef0ca248fc839416d80aa03340e881f702de07d46d78e87031a0acc14e81aa80ab03340e881f703ea09f438d83ff03020ffc066816d02de08e420b82d915ce0a4c0c48055040e0ac408a9195060e03ac16182588567106c265429396c24cfc5a9405585f216fc86882f71a1601520c0c3170d1a03a426240799f9a492a007c1bf001e01e40c041d1847203342aa81d104fa4844159829302de0b641708eff18d20be4245831b88f213d2170d07325da0d4419f90d105f24d6c4964293819a07bc2b18293001e4efc77f90a318d10ace2d782b284fb171426041d18aaa033420d83170d1a074438d83ff01d213149d9914d12fe09cc21784d50b5e09f497682b393a62a8492b8b3484fb0ffc38d831704fa0be47ed82ef25be309a0e8c41b0b8a0fcc70841ab83a23b02074c207088d003e83992ed00f206fc85a800f213503360668323061201ba066c2b301d203f43e180cd05c2503c4178f6d105a3dac18d83b106ca0c5c191806f083606aa1b2ca69148a477c538431b944e28bc8ef8a1e85c303f402684cd14ea292c54185b1129903a61ff871b05660134066832300de171418682e1062e0ecc6d98567196a08ec08182b104524f640748fb285c30c8c037830d03520b8203ec1a900f90c4e02684f3086a285a179c0ef23990ace1598323061a01ba171c10f12f10b0e2f785f109bd0ace2e282c30ace36cc75b82f307660c5c1618db30b8a159c191806f07e61d2413984d505660b8c3538eb085e70b0c6d985c50ace3adc16181a900110b0e191876d00dd09ee0e3836484eb0bdc13d85f484cb060497641e185e620ba0e8c0791fe506a6291847e831b12bc77f8160825b0fb42ca820e82070c5c1f98fdb18fd03fe27f838113450336191823900df03fc02b83cb001a03341d9841507e617147088523025a040c0378db304ea20b463b8a1482071c6c1d9831704020c3c2d3823b1f6648d44968df70206172a037c06f0156479c513412d825a4c5c4d240cd801a015c07f80cd145101be0378a0a825b265c2828557282a4c12050c3f3014103fe02b83cb001a4dfc07f41038bf2437207fc0ff09ca04b207fc0fd23ce1402066d33f14d5015e02b83cb015600341e58043019a03fc1dc83f3031a2e240d48beb0b26099408180b123422b3a0d4cb8907720fcc90881a9159d06365c783b907e606340d4c3ed0b2a16c40fe86a3111e1aac9b78879062605fc3cc8895063506360b88ad481ff00341e5804301fe03320b8d1e7011903fe07f84f282070fb4153840f03fa3e2c433886f10e21f9c3e58765062630543d3820e81ff03fc2ca85c50cd601d207fc40f01fe479c5578a17054e4a44351888f159206a49b740ff801210f2066c0cd01562c72066c3f326aa03348f3846b152503360468a010116002454980b515f21d740f093211639025e33180cc80a7495470a4043808602ac1e5404389920f2c04b83b901fe014c0c692270085014e02983b901fe4dcc021c07507721554161809b0a1e05c402140ffa12205b48d080cb01aa0bec0c4809103dd025e264809707960034275810326e616c400f80ff03a24ffc15388dd0aaa3de427e86ac8207025c08183ca89d7018c2e28f831c7e15d48d0929d27be423482a92110e921b647c644c98992025a269c7a910fe485a264c3cb009a040e207810286b725e428384c8821320b403441038b620d6a04bc3cb001a025c275405387e60ee438d8052819b1d7c30840978a32063458d40538a16129484885a30816042408180cd004e1314269809700a607bc0fb835307ba14e228ccb1b1c7e139447189c689d70f2c00685010a3201348f384eb1f4201d228cc519009a168c38d91e70b7e12942058713021203344b986911f4211ac5444519854e013420580f10b5e4d1a132c2a704ca1842280c9c7032628a2279c0fd14e90d6e4bc843101e21a741ad44eb8b26165454b42cd8ac60b32272c5951521133607e8a2a88cf173c68784668963164c59342cd8a160b32246c6a305d10d9e33f83ef06cd0b3622e809b12f212540848103059911ae2ca807488ab103c2d8840b01e208b43d4887f111d102e2df871b0b46139201ac50b013600d421843cb820a2e6a1dec917281d075e27f81d6859b1134013418d81360ee416189790ac6) (ReplayFast.packedGroup 6 0x17c02980f5017a023c2d880d7010e0fdc9598b65012e040206bc0871799023e1378b0a80a7017c28280bd00a6017c007804f1f6648d40b280d701da0fdc0588951011a1d4c07884130b4e03d408684bf23621954053808f12d24f7a086cfb301be252432a8019271616fc252846902f9040632a8e6481db017c06b80bd00a6003c2828fb301621d4c4a880f1011a03b41e48979178103b628289510842023206bc0bd001e013c02f80f50a0a2c2c7d980b115ce035c33b8ca723c24984080405f80a6003c4f8805f140a0cd44e9405f801e02f4027805313e203d44e380ed2732017c4fb86e7194a465c12d808c81db02f491a816524e2003c027805313e20f9c07a89c70b6207f407684ff13f6017c4fb83a1062a1aac4c989e9011a08fc4bc405f86220edc91a81651f6649c402f89d281db014c05e80f5138e104c2d880ed011a04344f482a709ba4d1c12d89fa821b014c05e923502ca49c42d380f5138e0fdc11f89d312f2198c8d881cf0d3a01fa080c61d245503b62d8891a817b03d402980bd01da16c4080836302cd040638d80f500a602f407681010b1e16549b98505262e254455b8ad5094a16fc38985070ac625e40c4823f089a4b6a080c5b10a0a0d8c9c59425105a1b940308ad481db03d402980bd136e4d142d884b913f6104c1ba8147140215541ad40bd938e139454892590f3220bc3b44097979a093c5b2407f89564f7a02fc0df0c3209d495b861f1b61014e02f800f00fe0a6c1cd91e700a6155401286990dba025c21680bd16ca19fc67a40bd849e0cd414a868117cd025e5e08bcd169a13fc04b407f80a6155404d81f502fe017c1fb830d001e00948f385c50e9216bc05e916f053647ec086816116a5009604d83f723ce080438d923524e23ecc2fe84bf02ca032c17d80ed076e0774211802507ca0b2c0808461093201fc07dc6510c3903b691a81651f660bec2fe809b03ea01ec09f8494817b003c2ed8bc1079613fc805405f81f602f402f80ed021e0edc2d884b9061a045c15393470e8a03c44bc8bd2822f00d45d5410f81da03ec02985550136104c2ca85b1031a07d40ab817f215204b2076c0fb017a017c029811707360edc5638aa1062a07f42aa80ed0fca05fc55b810f05fd045e08b817f034a043456340fb817a017c02980f501360f9c2aa80fb022e07c41cd83b702ae2c5457383152306093c19940fb82fe06940868b14817b02f402985570136155407d83b7193a18d207dc1f5061a05fc5e38bb2817b014c07a935480bf014c07a81c1001e155c55f8b0b179216541f685b109722f0405e8bcd0c22017c20782e3079502f638d85a3017902462d881e10b99014e048805301ea003c2e2819f23ce0fdc18686990e9245bc14d819b0b62074407d8add03fd03ee1f385c50e92026c2b18f4f25e63c1407d82b916be0d3c5a341d18b8a1d2434c800f0bb63b1a0cdc5c50e9207440ea819b0d06250c57341ff8c220d8443392d3167d066e59085af03350746588836d16110246029819f23ce02420cfc053033e09f4090814703a22b1c1db81a5022d074609081470742460c373887b0ec21c5c3318aa0833f03d40e891e7033e2c6a0e8c0f509ca0c3403a8b00817b16fc0ff405380a60c340e885b1017a1a0427f836120162eda0e8c053017a03d42d7830d06c2066e25681d11a022c1a029c0bd01ea014c7d985af0162067c2c8868109fe066c1a5887f28262d820cfc5af0b2208f2029c0bd0b2209642d88053033e066c55140538b621644029419f8b62164427f819e84b302f407a82591526030434084ff0696214c1be8ae884b3164407a85ad047b066c57341d5847a2c8205ec1d523ce03d412c82b317c6479ca0986e510f61d8405e8b588567479c58d4259801e479c5e041d5801e075409080f504b209bc0a380f503aa003c12c8ad9066a2a82150c3ab049e198c77591751e6509be593833515cd096676d8b0b0b622afc2e6882f1eda3e2c090825883ab0484137814704de09f456a8aa10756198c0ea941284df09f41fc80f5001e2a4415083b7061a2c6c5738b010b460eac12786630d4647ac13742a181ea2c8c58a81fb17d20a4e1868b0084fb03d40078b0b157e04840a34259828e2b0a12bc413186a14b48cb4091a46a3ecc22280910bfa158c19b84650c3e126211ec2a1162507fe25287130599051627f8b86824f384c0a281271b35075637287e2828f16c42ca85cd00ea005a05ec66307561c5a00bc82d1ed64f4c41787990b2a0fb40969403017a051c7b581fd0826090400b413180ea005a086c3a1062a03b207ac0f504720c4207ac10d1a2a075407a85af03fe2e3c098925683ff4cec11e81ff170108f62d787b281eb08e400681d503f61f4c4f48a0101ea27720eac5af155a106411c8ab7054e170c0ea8f7281eb4cec4fb80f50649074627f8b2083371a0427f82570b91003e191800f001a015c2d6819b03a212c42919355047a17320e8c19b019a07449638eda83370c8c007800d04b2066c06692111521099607b937484b30c8c0078105081e066c02b8523019a48441dc839304b20c5c20a82650b1e24b455086cb0dca45dc33188590e2109961918057020a103c12c8415062e148c1c980cd077216b416b42598a460e4c1ba856b070a2b1a11ec82d1ece4c14082419b8b2a0c8c00780570336))))) (q (q (q (ReplayFast.packedGroup 6 0x159c72e406f92a22872031c95100c5013600f80cd002a0484000804d01ae0234037823912a2288a037c00104720054090804d011a007c06b800d12a246645138063105e16441ba83e70f8e0a2201fc2390001007e0008309003d005609680010472005400189a4802b00540aa89a4802b4e64a07882d1ece003400f9413132d003618480008007007c07f80b4800316bc00a803f00de000c000800d0486025441787990d4a01d204ac5050b9d01d60018ab680df00043e9800313d100fe00080150876024200ac5af0002000c00a87d3007e01d403780b480eb03d45208363141d01be00180010a4604a40018a56807f00043e984190b86000c006899d007e4cec4e5823713ca0e74473403f800604c44ce40158006000400a8a568007000c0c9803e80af0eb40b4403f80060244000843b0fa604da001c057007e000c47185951429015e000801f267600fc09080b51a2a11fa01fc0010fa6000c4d2841101fe00fc00f4003800604840008053011a106420880150876091405e83748007000c3908001025a005421d805680a7345406340038002170c04f8419267a091411b9361022626ac0ca80270ed6007a000c0011602014c000800301fe01bc0558a9116161a94477879680a7000400180ff14510006001800100ea024c28585930826014c4b683cb07d62ecc0d987991eda3bc439481c3156d01d600083cb0b6201d46768003000201d42098095156e024c5d98219176d02564b6812d048501d6000800300a703fc52b4001800603fc037809501f20004049850b0b260e0c08081b30f323e143518075038a4dba000c0ff00de298407f8001118a014a07cc095000603e407f806f0c5a04b455f40f981fe04b450a4001812612b40908000812b000c04a859501fe01bc04981ab0a1603e453f810103661e647788bcc81f3024c07f806f01f21154080cbc90d4a05243cb40f9812603fc53d840b01e2134c94f40958156000c07f809515aa2b6422a8092812b025450a40ab825a000a04ac66d0f5221fc982403f807e02d202bc04d0116024403781168087437403b400380ae000c02180b51602223c20886a310fa2c8c57b87d504b6418a021c0430006025425888e316010256001804300ae025400f8b010a0a223c43f8a291026317204acb0111c624a427240578b5e000c1e38467105a3d9c7db8b008087271c001c003012a015c0ac800f056e0c8c0218057012a03342d8933f01563edc351887910fe4dbc3d4817f031e4a7c07c89fb113227dc0808685140a01d428e8555049626da080c00f1f321b5463f90ab1121000e0b0800302ce040404585b104ce05b6282844e820304042d1871b02ce02d400f800302c205b41218371176505b605a801f0a0a0f2c2d885cf105e1e640b68ab70d4a0d8c520416d816a007c04685a30e360dc20b3c9550005058698b8002823f081c08f415d8aae02d2001c9e9000627c201fd34506e9000e0808003081e16c47db887f0f5208b407889791401000e08084ad02ba2814000c59307060fac20785b103fa3edc351836711ba01d443c887b10fe3d9c9b78d3d0a5a14ac2938f6d096e063c0c582570cf619e435887e90e4e03e425187870d9e14743b887770eae1fe43a780030886192416f82710eaa00041948327007d05760d1934512520c42080c15d262e075c026810112a22eb2080c3cb009a1204080808d157105760268a0102ba075c4a8415da732103c02683751401056649885051ed620b48cc4015802a007a0aacf65003d018e00f8a1e809b0134031801e8103007c0078a671486267c0408a22806b164c01a41458cc62a6a098c0b5003d045e08b899e825b479c04941178c1226aa02fc05f0711034e066899e802b045c0b2826b01a600542a841178ed6091c1ea8401042e055410d40d38b8605ac0b2826b0232034a087d06f22f2087a086c06d036d04162b8821c81930334530409f813e024e1868092804b1874012409381fe032404980ff009a0ef437289510aae136c8cb84fd08a203c4002885109e904062c883bc81270c3407f80930122289c2c8804d14560a2c1ba40c9809a024452c80ab0191024e07f804d01221f2403e40599ed63d9c02c929f0126485207fc30f003d03f61da818081db0fcc139405fa8a6017a06bc0ff0039032602684f2818f0fdc27340bd8f860072059c3cb173d025e0e080cc80df0c8c03740578646015a04ac323020902460e080fc811f106c18e405f87b60792001c0c90006031a029c33d086d0096331824f24563c2a00fc05301ea2bdc01289dd0b62003c5bb8505003e05bc5c980359a2e173a00fc053004a03d457b89dd003e48d40b292710a0a16c498b895116de023411f84211a1e25e45c3401f80a600944ee850501ea2bdc2d8800f16ee2ab42ca83e9003e173c416882f0f32083c108815902ba02cc7b38f6b00a62dbc20b80f515ee00944ee81fd1282104c94f92152306025434f8b8105521452012c053001e2ddc0128b9307d603d457b85b10a9a2e1c3048035171d009602980f515ee16c4007805f155a479c5c38145004a16442e4882d061a3d9c7db8b6e80bf014c07a8af700be15540b685b108261174287845280bf014c07a8af7001e2ddc1f48595024216c44a080910b9a05640ae882f0f3208442d885950b9a20b47b58130804b15540124053801e) (ReplayFast.packedGroup 6 0x9420b8c001236905be000836882db00045164169800229320b3c00113f1059600089ea82c3000452d415d800227f20acc001159505560008bbe829300045f2414780022c920a0c00114f904de0008bb48267000454a413180022c3a096c00116f504a60008bc4822f00044f9410f80022992084c001150104060008a6e81ff000450c40f98002277a07ac0011709037e0008b8a81b3000451e40d780022d9a069c00116a103460008b38819b000457540c980022d5a063c001156102f60008ac0816b000456b40ab80022a9204fc00113a9025e00089a8812b0004504409380022aea048c203028244b41648d3a811f16dc29d408780f601b424b40818aca07d203ec4970bc2126203ac1770e0238f2037c0a302664e72034c55f0b7214ba033c71d0e3e08c2032c4e90a6d018e000829880c32c2c3688b2680bf00041b5403596ca1b445a6400d8002003491d8034801b1a54006404f928e1a62006c00117960034291802b80020852006c04f001a0edc184802b246a05941db83f7001a148c1008061044e1a3495b831f1fca046c02f4061800200341fb830922de0edc02692b300a6093c5f2922b07561a049468ee680a700045b1404d80022e42015c00116d22e5c8da86dd05410036006802b24762e6c02685230056467423f404d809a00ac91d800d04ca2c2a026c02b247600344f8402b8002003401580b3007a27aa015c04d000200aa026c001082201345018b2517ba46f407b83fc809b0034026804f8e420fdc3a4916e809b0004026800113e60994587404d809a00f6000803c809b48445044035807a005200cc001179500360068019006900fe03580de806b0004006802b8a464cec10a4019a33a06a2006c01916020064015800d08262dbc8de8fa318b500ae0068f6507d600ac5d54019803200d400685b31f6e21e42a18af6806b3d9400683eb0b664bf458d4019a62e0062015c6d10b2e019200cc9c713d200640069173016216d40158f6507d6171c4ee402b87d64bf44fd40198002003439086370029003e0008bf2801b003400c800f176e003400c800f164e0064006800f262e2812007c5a5223605947dd852304021c6c0074019800200645da401f8d82148200cc001164a099400a400d803200345db8019001a2c9c98b8019140a0036191874700190066000931f0029005e0009314802b0004501400f894a16ec284858d070e305a006cef518cd000e2ea885910b63d9c3ec83c10e810006000800d001d000600b87d30002000c5854001802a005c04982e30001005600a859500320e0c00b8121000600041858b790aba051a00cc01701fe000c53040178b5e000c00a801713e20d8c0ae8b76802f000c00b803f1615005e00c80150b2a16bc2e68003070602d400b925716ed005e001800105ba005c4ec4019803e00542d780030002034c1b18309148500560018015157d000e00c804d0056006401a80b5000616bc34983630689013604980ff00020b8c6d9402b80560062001c0350006006400a8472806b155c00c402b8aae000a00cc019061a0002010c5671c51006600a80191db600042d785cd105e1e6401086a5281a007c53f8701215a0c2452440218b5e005400c801f142a0dec56c40198b5e006401080b5000600542ca85cd105e1e64352940d0e02495c52440218032000c00a8021268a2854034883310621e0c3e087630f2a1d8401a4021803216bc2e6883310621e0c3e087630f2a1d84010802b006b005400082dd0a0a0364550402b8006005450a4021802a26da00cc5af003e006449d89a524ae00345244019802a007c2d78019268a28544758069105a20c47b388170ec215ac2ea88150dca112436686d30d421a7c299806702ea115a00cc019002a168c4db85af0b9a20c43b088330ec60fe400a8a15075a1b9428284cf1541006600a93730b5e173441787990032024400a8003016a0c4a00cc01f002a4dcc2d785cd105a3d9c01f8091282628a200ac12d007e00ac0108035002a025c00c802b004216bc04880871eca2bc201ac593002a0e0c04685af0b2605b2015c019002a025c5e680150122129401085a5012e070438d8285002a02342ac8069002a156404b8019105a3dac3f7850507322b8a010c019002a025c4f84019802a15740008239003200d401080150a0a1744419802b15ee10fc5734035804200540488f6515ee0fdc00a80910b4a025c08781c100ea2b9a010c019002a0244010817100c20422010c505004100660008239025a0054048800100321db40b84019a6fe271a00ac019002a04840008053009e0054282801f0b5e006402983f7009a169406685c50e9200d4527810f15ba28fa029cf650099013e11c808080330064031801f00a601f200cc063009a007c0668a61003e033400080150a0a0eec20b81210612013c202871b149201bc91a894927d61de404a87dd00320bbc634406f802a141400f812100de0232031c063003e0322031c0010836013420285a70e36018c88d8fbb24e2034413b84c704660bc43ee4063802a0484031808d0a0a007c06680010612013c5248949011e025632a8a1c811f007c1a082a51f7602c400a850512920f9c0008019049e0aec216808f0f89006600a84130a0a006470e869d0861018e00a8505003e03340008309009e148c031806f80de01d612785c51b66)) (q (ReplayFast.packedGroup 6 0x105c01181690cc6028c055923524e20314087922b0c3e0aba062c0ed01d102ae331830902d210ac04b8013061a4e6c32a810f01da0c5c68c8fdb1b61028e7d980ff016e37c46fe824f01da043a011c0ab0046004c04b80a3013231a46cf8ddb05ee048c70b40a382ea105c04b842b0e360104009809f022a009c1a681a1118101061028913245a065a011c09701560c341849411217a05d4186830901d6168c38d842b012e004c20b80a30082039410382b1094e008c247848909a232ac6624023813e23040118c68808303ac024804103de07dc2458c6919560bbc8df80228147004c04b82f701460d3463440ab812e0c34006808d034a017430e9410807f3ecc17b8397007e36c201ec09700260c240ba803d01560eac0968655074a0552055ce550156093c9b6815481574db407a405f826e03e404b80130612070405580c502de031c01e8e55025a03d4628805e818f0704062816f007a395412781552522017e11c805e818b034406483a7007a00ac94880d301fa03340ad80b7080638940248dda815704dc07c8097061a0c2401e80ab018a021410481c1075e367c9cd86631bb639f405b80b9091e122406f85a32001031610481c1025e034a055c13701f200f40e08175012e004c1868309022e031405592351f6649c49bf80d70eda0f5a062c0c5017a195406340c5818a31a407d9072818b48d40628c23044a187c1ca411781fa0ebc08b80111f66017c9fc4117847204ca07ec0ab00220332074c0e90c860c5c100828d02063f6c0368db081f304dc1868014813f03f43214097861a025a009c30d0026025e216809582ea0052009c30902e202540ba842b0026025c33f804c812f01348fc917f0d02003c01cc0390291004e04a8175061205c483791f9085645e476c8013012e4acc8ba809f015602dc6f2409f9b4e39fc14e8eb8812f47e465e8ed922f245d413180d102d20a440f78bf905de008a04ac30902e245fc8fc830d012e03e4005867f012a0fe401c409782e20c3408b809f061245fc76c917922ea47e4131829117f20bbc04b8f371c760cbc7ad4097997a10ac009802303de025a0b8c30d02cf00f400a411184060bc4997811082cb31a4791907282bb140c5964083875238946cf808310c904be0ad83ad053d030e25285090b76116406184f6823f14242ce863d1881046e2ad85d4820b17bc9d3409d8406047a035c67f0cfa2db2014c2ad15ea19fc590400b930234bc0ae868101f1001e906811b000e0c3417b830900d6105c17e8105001608141ee8203036e416437a400b87a20f747f8809d0052002c09783dd07a200a40058c05271a199422f81650a1a4aa2014d353005102761018205036a065404e817102ce4d4c0c641678b160f442c0857907ba25bc286941b09e211b48448166832b0f4410083dd275905c61018c4502e2065405b89bb139e4a5450041958402080c5438a9d252a2a8a0b8c20315be2cc494a8b36820b01ac17e82f7000e162c10285810b0e080c20b81051fe206d40b88552820b01ac18482fd05ee0c340038105032a150417b83dd20b20c2417e830d000e162c1e8858109e2066c0b2809c8337178437041958b1616042c3854b02e3138c97741058dc608141e883dd040603c403981b50a8e03b4082812fa19e3942082c5810b1613c4602812e80d70c2417e82f7061a001c2c5820507ba080c078841700d648341c7839100e606dc371854725ae0414097c2030a1a465c0664105825e44a424788b280d70c2417e82f7000e08141018105036a02741dd806a813b080c06c80cd13060322035c007061a0bdc17e8309020a080c10281b50b1605c43a3818d03d601ac04e80471fa6143434c8166831b327c5ff8c9b04f632120b8c30d06120f443704167997a4a9c8df8c3116b1041608283bb0b1616042bc81650a1a4a64a0d416582de327a082c3bb025d001e10282dd061a0bdc17e8309000e08fa014cc031dfe3012003c205040e0d340e08579005202240038175085a327c5ff8cc1020a326a003c579013e03e400386810cee057422691a6825f300c8ba8c04820b190442440e387be098c1a940c5818a3982008c011060203763e98014802710b40c9401180220c0400984bd0e91004e180817480231f4c046800d02e22f445038011032a0fdc21d85c318ca004c10b401182e21f4c046800d08320fdc0088c9901ba041411b40118fa602340068f65003a08e40b88301002217fc5e88a0701c6059c0b292bb013d038e1fb80e30296004c0c6810481c70c0407194348023106472b83f7083205c409787d3011a00341008dd3002201cc88d83770aee0b4a0cac1710fa60234006841907ee32643f982350ece08da097c21d025e15c49b04171883205c472b418f82c213840b441718fa6023400681a7035a21dc3e9808d001a069c0d68227003a0c042d4818f286a15448418170832739fc6d381cd1c5505c62b381bd076605c20c7c1ad0b521f4c046800d034e089c00e830102260a340b8412f842e08747f782208027106499e8013046d038e07180cf08320374097923502420234006801d007a05c62b3832102e21bf20c6c41926c615420a1c03d021d00ce1f885290f6a1aec43380331ed6090411581430459062e2cd80b480030004176402f800200ba00ec00100390606000863682fb00040f141758002) (ReplayFast.packedGroup 6 0x479c03585a10fa610b4212807b167e198c19a82e917321a74175846109e901ee1f7859723be34f4433869d1ece13d466e845d0dc61a5403d878e80b31f4c027800f061a0c3c017810f00d6045c20981110d3a016455a8aad079e12cc55c4059861a0c3c035800f252e219c7b3941300b212cc5b84059861a0c3c035929710ce3d9c8c0800f0a2210b406080591741030606086ba822f2b845778aff1516198c8ef80c110ce21bc2038f670ec60f0c8de86b309762c0a088cd3d05d2166c0a2410f861e1f4c186810f15de2ab42be800e821f1f4c007804f085a0c3433f810f15c22a2c3318f8b10de1d8c359869d020d043e186810f0b362ada087c67f001e0c3c01789530e51041e629837f08f2003c28b830d061e323c09c837f094a4a4c07d8db0809f003c4a3804f0e420c34187869900d63b1a027c107001e0c340278d2f0fa62c1c087855f1775043e2098d2f168e00b42b28a5c809f0334007830f009d041e8d5800e82034f9c88040ff9b3e39ec0e48e42807f00fc4f140fd84524fa427d40fb9a6e3c040fc8fca81eb049c72d40b78a1a11741e2402595ce03f40a380fb15ee041c59383f906921d1c05b918722821b849748b0b24c2009205bc147020e2c9c07e89c715ce03d4514808501f62bdc6978677152202dc1f6815d01fe040458d410781f62bdc1f78ae701fa271c07a8a29028e198c33f8f8f21262c6c5489173016203fc080c069164503fe33183af0dca00b42ad83c30e2e0b043e7886081f7128407d8b2715ce198c07a8a29075e03fc13c8a91162a057c58583b301da39f207fc0fd138e051c8b98f6501621d2c58d40fb81fa271c0a3859f1a5e1d1c616867706122c6c58081b1016202e47dc8a9081eb051c57380fd0cc603d457b80fb01fe2c2c1278335164e167c1a48d2f1fb248a493092d1162a20a43738f0881ff0fcc1dc86e081f7198c07e89c7028e1d1c59383ef1f1e1c6458d40f595ce198c07e89c7028e03d43a38b2706122c0413c8b15076e16ec07d923b15220fc47c7832b163503ee58086a315ce198c58580610dba0eac7998f2f1e7103d6573830901ea03ec58040fd95ce0334593830f15ee03f419a8b0a81fb2b9c0a380fd164e0c343a38b01014203ea07ec0fd15220c3c57b8ae707460a4a07ec147061e2bdc8f39173163602c434080cd164e0fbc8ef886f0f96478c14940fb84f22c52054c3ed2435013630080a8801f0c3c0078012805f0fc41f78aac801f1f4c017800f009a051c1f7819d06ce05248f3818a81f3143445340f587ea45ba031c06303da1892074c207040a0d32072d41b0a1a0c0a031c0e5002a0ee403140e5885a05d2015c121005502f61d980bc801719dc00540e385560bd206fc1df06b103761e980e281b7084c7e440d9928e0952068c0d106be45cc00e80db002216841008c530aaa310c04681b90dea334c43d8fbd14521bac2db8191192a146c04f40d194d645cc00e80db0b42310c04685bb01a23d94058801107ee29fc5248a2907de19fca0988790f8e3db415f8c5b0e4a093453086cb08b503262f5803081470324051406d80da4c6c7d581b681af07dc0de801c80b7016c24e40658cba194424b401f89da019400f40d382b62dda052c6e51401000e1d6855b0dca16cc001404b84c6012c16780e5040e029411d40d18e8e1f6c25a40cda35200ba051c9b501462af2064c16313dd031e02a8107138901ee9498395072201ec0a881b6800300040a040c582220bc486f8c98817b0c5c20a930a805700ac056c147002a4c5c009401987e612a2000c0010031024e05683e48057024c01540bb883a437c11b81a7090502d62f984d88167066486e409f8b3a12944644097812e508c5af40978cfe19f45994093802202d404980dd012e3454184801302ea10b493185ff02ee006404f810104a6036204fc15b04d23892049c0dd012602dc0264093809a024c06e8121012e34540ba809f003a04a407583ad0175027e04f809700320fb40ad820b0f2e1f444bc80f1023a074c09b409f9a2a0502049c0dd024212b404f80eb0146024c68a84ad003a03740ba809724c602cc07a812d073e02ee2168dda81671d74009409381ba027c05184ad024203ac556817d012e02f41f3823924c63094049815908120c548a840a3817202ec556409f813e498c60780f1023a037468a84ad003a170420c80b325fe028a059c43302b1028e0518093081a1b9c17340a388120984373904506e5027e93180dd012e02f405c85c106120554059826110fa1e0c0d740978fa6059a019c3f1033a16dc019405b80b61992047c5731df901fe00286e503e5017e16a864680bb15d488f40538bde4e4201fc3ad007d00ce0fd867d006500fe2d986e50ab60af201ec55f0a1a023a01cc6631d06379c73e40238da22dda009c013030203e2009c13701f2017c02981750e3610ac04b8013061a0c2420b803d0046028c0208039246a003404681a500ba187401f816b0402010403f922d0fe901fe006808d034a4adc1ca802705f201fa01cc417012e05d4215871b0082004c04f830d061203141d5812d017a08e409880390dc61b9400481a517d900e61f6800519ba431c32688790cca1e643118c1b007103160ba8663044a41cc65c922d031202ae00286e50011028e01183ab0285008e01e81750e3610ac04b80130612))) (q (q (ReplayFast.packedGroup 6 0x864f282391385005640a8a00801727ec1f890b310ce3d9c3518021002a280405286f519a6002c18489e4802b1a74259801480430084351869d13f60fc4859886d0ec2082400a84b31402005400f8033003a012c896823902fe00fa025c9c10da2046a019c01f140227ec33e8015233a26fc4e083090dca1b440758699018e002c0598e08804327ec2098032800b1bd4052800480034cec3e98167002205dc000926300420c840a0400b80161a64762401f803e44f4022c31707660fcc6e88018803f03b400a80b7003d009e07290230965007e00f835707660fcc00a80a10e8e0c5c20a802701ae159400e90c516e62f845fd81e91122064c94d83090015009e1d983f30c86037418b80451ca20b143cf90df040a03a40868e6118fd007e00a802d0142009c3a38317082a0ecc1f9804b003e15e42ee85df07ca206c076849d092601c402f83111846040a02fc309184602f200fc3f3005a0ecc20a8317002a02843a380270096017c18480ed0112506c9ed80bd20ae433c0a580ef2082037c101807d003e25ba02fc3f3005a0ecc20a8317002a02843a3802700961a644c08cbd07ca019c92580b500bd019e18b83f3082a0f941d980810be202d44488fe103ce0ad42dd806681030c5c1f9841507ca02843a383b31f9a017e7f083108097022c1f1871d07c2098c1aa804b0d3226043728ec5016a1b62025c2db0c56017a013c317082a0ecc1f980e701d64eec117804b004e1bec184903700320d54053823b01da02f49628c090aee15fc611807d252623a42a380b5050500b600a923b003a00442d089c70826310c046802d13a501ee3868e9880d71b948de918b0e21019e049858c80b317ec2f7865901b5013e56c815b1799003e0078014800f050400e8947005e00240038747003a0344372804f19ba21e453f88c31429013e8968747003a03445058997145e23648498f67143e46f4184828a800f00bc00e800702121294027871b0b4616cc02c8203083208e42e181611ee64d847c986a301e2044c01380e1031d016608485b302fe05b420992cf2825013e00381810029001e068801d0b3a16ec2848ffd096a01640278239061a03f46208fd119020c64082904f2042019c86180070985013e02c801d0b3a14242dd84b51ffa0344035802f0b6601ec69d811f0cee0c649f381050de20dfc027846d1fa202c40408a1b149e135c52e40818b66127c52b89150d460c146c0407b8a12167407e8c410202030c1bf90e506dd01ae0458a4b1506296450b87d30b360d9c51540598b76007428484b5061200bc035804f8a1216747fe804f00e6027404f815300b204640db406b805e16ec00e8509096a0c241fa859d128e3ff4068871d0e3e013c039842d00d61a24225823080d7098c1ec83df003a17bc22f90c506fe0d544288f63201e05dc1c8833122ce36c451940598b3a11342908fd1234e17cc3008788809f142408b403b800a1c0c38387051d590036006808c805f00ec040804f00f60e8c01d807b0cc600bc040867f00b21f4c027806b091a2a3a035c03b010219fc0354081861e01645c3802f807619f4017806b801e0fdc8b8813f027a04d403d80cd061e016434c830d23fa480c212842d00d60a5c797831a805f00ec33e807b0cc6013c187802f216605cc437407b819a0c3c02c809700761f4c027800f00f602041f782a723c602c48b98087150e02a4572408787de0d9c0ce859b153d02063e287cb1ece21bc8ef921715c901ee1878b3480b30c3c02c8b3500b200ec8f3800f0fa6013c0348aa11f16166c43383671ece4c14574403b80f605fc0278bc70075016600780cb128d00ee01d84ad019a1f4c0078aed0196016201dc03b009e1a8c9b8807a80f302d403c403b8076020406687d3009e0c3c0148afd1642198c13687c7109a042a040c07b019a1f4c027800f061a0c3c5768b3b16be025c2888125154e0fdc8b8918701aa04d40a5848d05f6197c230808701e613d203dc0cd0fa6013c187810f022201ec5768b3b16be025c231407b8222003c060842d061a01ec797809b0102007433183af1cf9026e060830d00f64154797830f085a407c8b2822480f704440608107085a003c03d809b003a0ebc740407b80f6020400e40cb801e167428b842d019a0c3418780cb01f60402088c00f0b3a145c08380cd0fa6013c186830f02222bb459d85b709c203c41ae8117894a1164061846d1e010446007859d0a2e030421680cd061a0c3c0888101019504460078517018210b4186830f01f704d409e84a5191e116407d8f2f0685043e00780c1085a03343e9804f061a0c3c01d85170b3a479c5538aad152e0a9c2db8663268e12340788677094a323c22c897301f63cbc9498910807703345b280cd0fa6013c187803b155a2a5c0ed8ad280770304007842d084a10ac186820122e216840358135027a04fc63492930b7600ea083c6a3009d032e083800e8183013c351800f019a0304027830f167647f4553875d128e2d7a060cecb0cc60c341df407b9d0236a40e38e4a80d7032c007918704020c34187829b1dc60a0412e4059928e2c82027c00f009e1d1c1868bb70fa60094007804f085601648b8813f027a04d4186830f23ce01ac3a38699085a480c03d8b2f0cc60ba434e84f5252611e4148407b801e0164027842b22e204fc09a830d061e) (ReplayFast.packedGroup 6 0x106216804a806f01dc02d803700ce00e42368048806f016c0338077007200dc23d8048806f017401b804106590176033803900b601dc23c804880b70294006805d011e110402d405d813a00dc0158487090a018c111805c80c700ac2428067007244040158487006e018ca158db080c710b404e405d885a36c202dc0a100ce00e480081eb092d00de01b929300ee30f201bc0a11bea029201ac035087238b200acb59002a003400e83af006e3a1a00ac015001a007402d8b4b006e0ebc331830902762e6202dc06d001a00740ad805b02be2d7a02dc00d003a048404280370105005654f800d003a00541848ab500ba2a3c20c805a80bb2a7c55e83a9010a16dc41086330f4a13f43ca80650aaa060c0ec4015801a007455e83a900da00dc00a8ad280b7003400e83f5085e00de0e08121085a005c02d91e523ea0084032847b090e10b402e801b084e3aac6678ded1d823a4474e80370cc201dc2789149050e2df202dc085004210b403284911b5d010604781f9010100ee28180b925b20832006c0710019004e3728620801b004c02d802f00c600340108065084a10ac004802b010e15dc01d830901d604541a6804108fd00ee02d8089004201fc02d8063002620fc01d90c521b9022623e848f1e5e030202dc013005e003402d802b0136008406185770af2127424d842d08c207dc0fa814b00a2181c0bd81bf103608ea02dc05b002600bc04480ab00420192044c021002602d464e849503ee0144044405b802611bc23a80b7016a016a05bc4750026019401780aa80f710b40324013802601ec05b80b2813f1174010809e80fb2b643688abe802701f40108013254102de8078627016102be2cb8a04813f126c24a8051017d0266502800b136d02260448086811f00e48d3407f807e021a009c07b0132004c228807d00fe023c2a581a500fe012404784930112203c2a4407b8026114403e807f091e023c057401380fa01fc0098049007e027c0478063016e11f42a4895b1d2a01ec73b4013813e01f42478012813f027c23880631ced027e24484711d2e1c3c03f807d08e212247a1809f0c2e1c2c7a240bf8c4e02fa05bc07d0025000605b8000818703e4000406980d20002060d049000102460488000807b00f400040bf8192000202ec05d0001023e0478000816712cc00040b1817e0002056c4b5000102a66058000814f15bc00040a586fe0002050c4590001027e2978000806300c4000409d928e000200dc01b0001026ea0d8000812f461c000409586920002049d171000102368b98000811317ac00040879ffa0002040cfd1000101fe2dc800080fb158400040798abe000203bc5bb000101c62b2800080db1d1c00040678a120002032c5e90001012e2f380008093178c00040458b42000201fc59f000100e62ce80008057314c0004027800214242dd906d05fa0dfa010c50d0001004e0138000801f470c000c00f005600040094017802e1684621804b002e45cc01c82cf007e03448c380490006008409080110402022c03680450dba05e43bc8061029a365c60c82d3082a01c2022c045002e00fc01c9173059e01b40108121011603442d080030022028403886f5010216ec8354045802e00fc01c9173059e019c03682c706123d94068918700921684001802102420fdc0088201084a10b42f085d700ca011401940658242022c03886f525e202049a9849101ea01dc72040458b96011463f86bd1cc20192036cf65230e45cc024801109f2052c03681b9209a0dbc076804500fa0282025c017007e45cc01c82cf061202c42d09187000600841fb80110096310c090808b00fe16f42e583170766017e05a92aa8097005c01c830922e602c400180210242012c02f808b00fe16f2025c017007e03448b98039019e461c02485a10006008403c80310b720e342af86bf0bca30bc2168477009501e602481210116061404481210ef100e600b803f01a245cc8c380030042048402f808b0072021c0c280790ef20124044d04d1b2901e61fb80110b960c5c1d98078810f005c2d0941b040200441fb81210042000c00b9173230e168401f805f0072021c1d9842d0dba1de40308dce810f105437085d70066172c18b807880ff03dc09590f08073017c01f801103720084090808b002e03448c391730092000c03386f5007217842eb807100fe02063728d9880ff41d49a9847b20d901c60c38185162900e602f80170dea04841888417007e0084045918722e616848f8807127ae144c01c40778dea3924147807e80e30eec20b800302420fdc100935f0492038c19d86e51839019e4c3801680bf005c2d08c42809736540e580fe807f1a5400b4003802e000c34a80d0800716846218002807310b483b400380061bd4010812100ee022a001c085038245cc8c380490b42008409083f70022080420a89870abe022c001842f0bae00cc18b85cb016a3f347718354806701240bc82af209a053c0a6838f28a60e2c2c68fdb05a619cc6fb40038382055c1d986dd006a413400181851c99000e5718aed07d61b4400140218042048401980d9012900ce77a80218e8e005e09080110159004e00b8012802b1b4401c400b87e227ec2cc867d2166219c7b3800b1a7a00540109263004900864fd859907e219f469e90b310ce3d9c010826113ed0086010840d0e7d)) (q (ReplayFast.packedGroup 5 0x440bb802500da2f440e0814b1ba601cc01781bb076600241f9801100924314021402f800200b603c809e805307040bb4025838200940bb80010051009600080250053000c6d74025804a00a41d981c127b63fbc5e88012805302740e083f305ca00949ed905700520c2405e8012805300940e0803307e60b949ed90570052025401f801321ba0192014c0390002010401486991baa36340e38dfe804b00040e0802506b202c2012c001004a0144058402583824ee403140018072000401240138a7e00e400940018002374c0488011038220d40f58047004f020400240019ba60704000883503d600ea00fc09100221a6401740019ba60044037841926c62f4404881c1005a20d40138047003e1a64000802f8bb600bc6f240019ba607045e8802d106a10649b18027008e006464c82390001007e5e881c1002a0c2400c8c990003000479780b2802b02440088bcd002a007c55f404587f6098c12f804480930c5c4b782f2807b009401cc03d004200e4024403d807a001a024c03d26fe00da01dc44d0101001601d8004802b005400240038006001200bc017000900be01780a2808b01dc05d404180aa001201cc077015900260178008806f00bc0454033805e0a8a016c02f184500ae01791b6804f00bc894401f879a0012007d0930009002e0178310800b00bc007806d000a007c00589b7005e00144fd801f0cfa003c03680af001a0074022802d20361c8c4368761013601e4500811b13e1007e017800f00da2812007c077005e003c05480a7000a0262007c077001e0084056400f805e0014013801f082a01e4500801b001a1b7480d86e51b0a3d7c015808d07ee47c4007837905a64f0a015c02f20361b740068074804f01e402d4005800a00ac03b80670072010401386630091009e03b802f00ce02b401c804b00d2001c50086e5085600dc188805700a600cc23c8026806701dc36e8415001a01646b8809700660232029c077005e0c4401c804b085602b418b80ed00a601ac84490dd237e3f846ba823a80d73d5405a924a80af00bc18884150d96406c1ab831724964e041aa80b5237e3f8412e4037885600347b28309006e016418b80570d960d5c1aa927f0f3d015e017855b00d610444f44037805e03b401b901b139a015c4e54059805e0034380802f001a406c36e81771c7100160178069000900fe01f805880cb00342e5406380f2247a00dc0210035018620f80c480bb01846d5400f801e4584049403b864601740278be715b22d94042803a80bb057c1f58323159a01f4281867d0e5621bc3b191bb1541016e0178004809300bc4e9403d882600f2003c00d000d) (q (ReplayFast.packedGroup 3 0x1f40078022802f1b7400180971d0601f471280d3001e013a00ac6dd0006025c01a400b882a4d8c9318bd11ba6080c0e0842d084e0ddc00d834700150046004803d0122000c04b8011059e0b4413f90f3000b001400a40118006025c6e9802b1a5202440018097004e020400f4009807a498c5e88dd30122080c00181c107e60ecc00c831701ba08ec0308045009a2dca001c001005a009403680090006004401280090006004c03280b5062e0ecc00b83f300da07049ed8fcd20ae0d5463f927f245a10a2008c3f307be15dc13180210062004c1d9805f00c9000e014800300720024012806d00021b7402e40098382) (ReplayFast.packedGroup 2 0x200340038069003900060018091000201e401b800508fd000e000800500f2004a000c001000606f4010807a800b002401e841526c6024400180970022002c184800f085a0274002400f8002059400a400b807a024400486dd000600040058017075a2f340078dab039a38b2007c003012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31701 : (runProg 6 (evenMask 217) (s31701,get4 s31701 0) p31701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h84 h88 h96 h100 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4883 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6989,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z141,Z3886,Z141,Z141⟩,⟨(R Z983 u84 84),Z5042,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1856 100),Z6226,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2750 56),(R (R Z7440 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z329,Z4196,Z329,Z329⟩,⟨Z1187,(R (R Z5228 u42 42) u106 106),Z1187,Z1187⟩,⟨Z2045,Z6428,Z2045,Z2045⟩,⟨(R u60 Z3056 60),Z7549,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z513,Z4616,Z513,Z513⟩,⟨Z1396,(R (R Z5447 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u109 Z2321 109),Z6696,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z724,Z4923,Z724,Z724⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z6028 u64 64),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u49 Z2532 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4028,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1014 u24 24),(R (R (R Z5081 u42 42) u84 84) u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z6308 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7462 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z353,(R Z4262 u84 84),Z353,Z353⟩,⟨Z1304,Z5283,Z1304,Z1304⟩,⟨(R Z2133 u106 106),Z6520,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3158,Z7618,Z3158,Z3158⟩⟩,⟨⟨Z546,Z4739,Z546,Z546⟩,⟨(R u60 Z1417 60),Z5523,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2359 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4952,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z6094,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z4086,Z267,Z267⟩,⟨(R Z1119 u24 24),Z5122,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1954,(R (R Z6334 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u113 Z2927 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4341 u42 42) u106 106),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1342,(R (R (R Z5333 u42 42) u84 84) u106 106),Z1342,Z1342⟩,⟨Z2223,Z6572,Z2223,Z2223⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7747 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,Z4771,Z565,Z565⟩,⟨(R u29 Z1473 29),(R (R Z5618 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z6817 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z927,(R (R Z4984 u42 42) u106 106),Z927,Z927⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z6176 u16 16) u80 80),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u56 Z2641 56),(R (R Z7408 u16 16) u80 80),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z292,Z4135,Z292,Z292⟩,⟨Z1166,(R Z5194 u84 84),Z1166,Z1166⟩,⟨(R u103 Z2009 103),Z6374,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7513,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z483 u42 42),Z4402,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1362,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1362,Z1362⟩,⟨Z2275,Z6636,Z2275,Z2275⟩,Z3333⟩,⟨⟨Z599,Z4811,Z599,Z599⟩,⟨(R u93 Z1497 93),Z5700,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2478,(R (R Z6939 u16 16) u80 80),Z2478,Z2478⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z671,Z4896,Z671,Z671⟩,⟨(R u29 Z1564 29),Z5990,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z7028,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3982,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z988,Z5058,Z988,Z988⟩,⟨(R u100 Z1860 100),Z6238,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2770,(R (R Z7444 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z333 103),Z4220,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5238,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R u103 Z2058 103),Z6440,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3066 60),Z7555,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z524,(R (R Z4655 u42 42) u106 106),Z524,Z524⟩,⟨Z1403,Z5475,Z1403,Z1403⟩,⟨(R u109 Z2325 109),(R Z6712 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨(R Z746 u16 16),(R (R Z4930 u42 42) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 Z1645 96),(R (R Z6044 u16 16) u80 80),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2552 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4052,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z5088,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6313 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7466 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z366,(R Z4280 u84 84),Z366,Z366⟩,⟨Z1317,Z5298,Z1317,Z1317⟩,⟨Z2197,Z6538,Z2197,Z2197⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7632 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4746,Z551,Z551⟩,⟨Z1427,Z5530,Z1427,Z1427⟩,⟨(R Z2381 u106 106),(R (R Z6789 u16 16) u80 80),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4959 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6110 u16 16) u80 80),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2600,(R (R Z7301 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨Z273,(R (R Z4096 u42 42) u106 106),Z273,Z273⟩,⟨(R u88 Z1125 88),Z5132,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1963,(R (R Z6341 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u113 Z2939 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z429,Z4345,Z429,Z429⟩,⟨Z1347,(R Z5340 u84 84),Z1347,Z1347⟩,⟨Z2236,Z6584,Z2236,Z2236⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7804,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4779,Z574,Z574⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5632 u42 42) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2456 u64 64),(R Z6868 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4993,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1809 103),Z6184,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z296,Z4156,Z296,Z296⟩,⟨(R Z1171 u24 24),(R Z5202 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2016 103),Z6388,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3009 60),Z7518,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z491,(R (R Z4444 u42 42) u106 106),Z491,Z491⟩,⟨Z1370,(R Z5410 u84 84),Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z6648,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3341⟩,⟨⟨Z606,(R (R Z4819 u42 42) u106 106),Z606,Z606⟩,⟨(R u29 Z1506 29),Z5802,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2486 u80 80),(R (R Z6943 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),Z4908,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6006,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),Z7062,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z172,Z3992,Z172,Z172⟩,⟨Z997,(R (R Z5066 u42 42) u106 106),Z997,Z997⟩,⟨(R u100 Z1864 100),Z6284,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2780,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z340,Z4232,Z340,Z340⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),Z5245,(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R u103 Z2065 103),Z6500,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7565 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4668 u42 42) u106 106),Z531,Z531⟩,⟨Z1408,(R (R Z5489 u42 42) u106 106),Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z767,(R Z4938 u84 84),Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z4061,Z247,Z247⟩,⟨(R u93 Z1082 93),Z5097,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R (R Z6320 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u56 Z2852 56),(R (R Z7470 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4308 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R Z5315 u84 84),Z1327,Z1327⟩,⟨Z2211,Z6548,Z2211,Z2211⟩,⟨Z3198,Z7718,Z3198,Z3198⟩⟩,⟨⟨Z557,Z4753,Z557,Z557⟩,⟨(R Z1434 u32 32),Z5557,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2386 45),Z6793,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z895,Z4966,Z895,Z895⟩,⟨Z1765,Z6130,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z4116,Z282,Z282⟩,⟨(R u88 Z1134 88),Z5160,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1971,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1971,Z1971⟩,⟨(R u60 Z2959 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R Z5347 u84 84),Z1353,Z1353⟩,⟨Z2240,(R Z6600 u64 64),Z2240,Z2240⟩,⟨Z3320,(R Z7831 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z581,(R Z4790 u84 84),Z581,Z581⟩,⟨(R u93 Z1487 93),Z5645,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z943,Z5000,Z943,Z943⟩,⟨(R u100 Z1848 100),Z6204,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2720 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4165,Z300,Z300⟩,⟨(R u88 Z1177 88),Z5209,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2024 103),Z6406,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7524,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z502,Z4506,Z502,Z502⟩,⟨Z1382,Z5425,Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z6662,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨(R Z613 u80 80),(R (R Z4831 u42 42) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5841 u42 42) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),Z6948,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z719 u80 80),Z4916,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6020,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2528 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4021 u42 42) u106 106),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1004,(R Z5073 u84 84),Z1004,Z1004⟩,⟨(R u100 Z1868 100),(R (R Z6296 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2784 u120 120),(R (R Z7458 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4254 u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1286 93),Z5253,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2074 100),Z6510,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7587 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z542,(R Z4735 u84 84),Z542,Z542⟩,⟨Z1412,Z5512,Z1412,Z1412⟩,⟨(R u45 Z2338 45),Z6777,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),(R (R (R Z4945 u42 42) u84 84) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6078,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7280,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z262,Z4067,Z262,Z262⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨Z1946,(R (R Z6326 u16 16) u80 80),Z1946,Z1946⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),Z4322,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1335,(R Z5322 u84 84),Z1335,Z1335⟩,⟨Z2219,Z6560,Z2219,Z2219⟩,⟨Z3208,Z7727,Z3208,Z3208⟩⟩,⟨⟨Z561,Z4766,Z561,Z561⟩,⟨(R u96 Z1451 96),Z5572,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2409 109),(R Z6805 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z906,Z4973,Z906,Z906⟩,⟨(R Z1789 u36 36),Z6148,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2615 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,(R Z4128 u84 84),Z287,Z287⟩,⟨Z1140,(R (R Z5176 u42 42) u106 106),Z1140,Z1140⟩,⟨Z1975,Z6360,Z1975,Z1975⟩,⟨(R (R Z2993 u106 106) u124 124),Z7494,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z465,(R (R Z4395 u42 42) u106 106),Z465,Z465⟩,⟨Z1357,(R (R (R Z5383 u42 42) u84 84) u106 106),Z1357,Z1357⟩,⟨Z2249,Z6612,Z2249,Z2249⟩,⟨Z3327,(R Z7842 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z591 u16 16),Z4800,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1492 93),Z5678,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,(R (R Z6933 u16 16) u80 80),Z2469,Z2469⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z962,Z5027,Z962,Z962⟩,⟨(R u100 Z1852 100),Z6212,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2736 56),(R (R Z7436 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z314,(R Z4190 u84 84),Z314,Z314⟩,⟨(R u88 Z1181 88),Z5216,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2028 103),Z6416,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7537,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4596 u42 42) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1390,Z5437,Z1390,Z1390⟩,⟨(R u109 Z2317 109),Z6676,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3382⟩,⟨⟨Z618,Z4844,Z618,Z618⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5958,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2511 113),Z6953,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4884 u42 42) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z5974,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z7010,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z152,Z3976,Z152,Z152⟩,⟨(R Z984 u84 84),Z5045,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1857 100),(R Z6232 u64 64),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2754,(R (R Z7441 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z330 103),Z4198,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1192,Z5229,Z1192,Z1192⟩,⟨(R u56 Z2046 56),Z6432,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z3060 60),Z7550,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z518,(R (R Z4649 u42 42) u106 106),Z518,Z518⟩,⟨Z1400,Z5448,Z1400,Z1400⟩,⟨(R u109 Z2322 109),Z6704,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z741,Z4924,Z741,Z741⟩,⟨(R u96 Z1639 96),Z6036,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u113 Z2549 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4030,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1015 u24 24),(R Z5082 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1894 u39 39),(R (R Z6309 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7463 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z354,(R Z4266 u84 84),Z354,Z354⟩,⟨Z1307,(R (R Z5292 u42 42) u106 106),Z1307,Z1307⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨(R (R Z3179 u61 61) u64 64),Z7621,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z547,Z4742,Z547,Z547⟩,⟨Z1421,(R (R Z5525 u42 42) u106 106),Z1421,Z1421⟩,⟨(R u109 Z2363 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4953,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1733 u36 36) u42 42),Z6096,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2589 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z269,Z4088,Z269,Z269⟩,⟨(R Z1121 u24 24),Z5125,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1956,(R (R Z6336 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u113 Z2928 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4342 u42 42) u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1343,(R Z5334 u84 84),Z1343,Z1343⟩,⟨Z2224,Z6576,Z2224,Z2224⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7776,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,Z4772,Z567,Z567⟩,⟨(R u29 Z1474 29),Z5619,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6833,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4985,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1799 100),Z6178,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7409 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z293,Z4136,Z293,Z293⟩,⟨Z1167,(R Z5195 u84 84),Z1167,Z1167⟩,⟨(R u103 Z2010 103),Z6378,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2999,Z7515,Z2999,Z2999⟩⟩,⟨⟨(R Z485 u42 42),Z4416,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1365,(R (R (R Z5398 u42 42) u84 84) u106 106),Z1365,Z1365⟩,⟨(R u100 Z2277 100),Z6640,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3335⟩,⟨⟨Z600,Z4813,Z600,Z600⟩,⟨(R u93 Z1498 93),(R (R Z5796 u42 42) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2483 u80 80),(R (R Z6940 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),Z4904,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z5996,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z7030 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3983,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z991,Z5059,Z991,Z991⟩,⟨(R u100 Z1861 100),Z6244,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2777,(R (R Z7445 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z334,(R (R Z4227 u42 42) u106 106),Z334,Z334⟩,⟨(R u88 Z1230 88),(R (R Z5240 u42 42) u106 106),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u103 Z2060 103),(R Z6446 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 Z3067 60),(R Z7556 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z525,(R (R Z4656 u42 42) u106 106),Z525,Z525⟩,⟨Z1404,Z5476,Z1404,Z1404⟩,⟨(R u109 Z2326 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z747 u16 16),Z4931,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6052,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2553 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4055,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z5093,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2841 56),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4292 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1321,Z5301,Z1321,Z1321⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨(R Z3183 u61 61),Z7706,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z554,Z4749,Z554,Z554⟩,⟨(R u60 Z1428 60),(R (R Z5552 u42 42) u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2382,(R (R Z6790 u16 16) u80 80),Z2382,Z2382⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4960,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1750 100),(R (R Z6112 u16 16) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2602 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z275,Z4099,Z275,Z275⟩,⟨Z1131,Z5133,Z1131,Z1131⟩,⟨Z1966,(R (R Z6342 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2946,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R Z5343 u84 84),Z1348,Z1348⟩,⟨Z2237,Z6588,Z2237,Z2237⟩,⟨Z3317,Z7809,Z3317,Z3317⟩⟩,⟨⟨Z575,(R Z4785 u84 84),Z575,Z575⟩,⟨(R u93 Z1484 93),(R (R Z5633 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2457 u16 16),Z6869,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R (R Z4995 u42 42) u106 106),Z934,Z934⟩,⟨(R u100 Z1845 100),Z6190,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2713 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z297,(R (R Z4161 u42 42) u106 106),Z297,Z297⟩,⟨(R Z1172 u24 24),(R Z5203 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2019 103),Z6392,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 Z3018 63),Z7519,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z496,(R (R Z4487 u42 42) u106 106),Z496,Z496⟩,⟨Z1374,Z5419,Z1374,Z1374⟩,⟨(R u45 Z2298 45),(R Z6652 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3351⟩,⟨⟨Z607,Z4821,Z607,Z607⟩,⟨(R u29 Z1507 29),Z5805,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2487 u80 80),(R (R Z6944 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z714,Z4912,Z714,Z714⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6008,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3996,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z998,Z5067,Z998,Z998⟩,⟨(R u100 Z1865 100),Z6286,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2781 u120 120),(R (R Z7453 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4234,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1254,Z5249,Z1254,Z1254⟩,⟨(R u100 Z2067 100),Z6504,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7566 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z536,Z4676,Z536,Z536⟩,⟨Z1409,(R (R Z5492 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2332 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R Z4939 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6068,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z7205,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z4062,Z249,Z249⟩,⟨(R u93 Z1083 93),Z5103,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R (R Z6321 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7471 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z380,Z4314,Z380,Z380⟩,⟨Z1328,(R Z5318 u84 84),Z1328,Z1328⟩,⟨Z2212,Z6552,Z2212,Z2212⟩,⟨Z3205,Z7720,Z3205,Z3205⟩⟩,⟨⟨Z558,Z4754,Z558,Z558⟩,⟨(R u96 Z1440 96),(R (R Z5566 u42 42) u106 106),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6795,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z896,Z4967,Z896,Z896⟩,⟨(R (R Z1786 u36 36) u39 39),Z6136,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z4122,Z283,Z283⟩,⟨(R u88 Z1135 88),Z5163,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1972,Z6350,Z1972,Z1972⟩,⟨(R u60 Z2961 60),Z7490,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4372,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R (R Z5356 u42 42) u84 84) u106 106),Z1354,Z1354⟩,⟨Z2241,Z6604,Z2241,Z2241⟩,⟨Z3321,(R Z7839 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z585,(R (R (R Z4792 u42 42) u84 84) u106 106),Z585,Z585⟩,⟨(R u93 Z1488 93),(R (R Z5673 u42 42) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6903,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z954,(R (R Z5022 u42 42) u106 106),Z954,Z954⟩,⟨(R u100 Z1849 100),Z6206,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2726 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z302,Z4168,Z302,Z302⟩,⟨(R u88 Z1178 88),Z5210,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2025 103),Z6408,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7532,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z506,Z4508,Z506,Z506⟩,⟨Z1383,Z5426,Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z6666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3372⟩,⟨⟨(R Z614 u80 80),Z4833,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5845 u42 42) u106 106),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2508 113),Z6949,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z720 u80 80),Z4919,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),Z6022,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4022 u42 42) u106 106),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1005,(R Z5074 u84 84),Z1005,Z1005⟩,⟨(R u100 Z1869 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2786 u120 120),(R (R Z7459 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4256 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1287 93),(R (R Z5278 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6512,Z2083,Z2083⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7612,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z543,Z4736,Z543,Z543⟩,⟨Z1413,(R (R Z5514 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u45 Z2339 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z776,(R Z4946 u84 84),Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6080,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7286 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z4068,Z263,Z263⟩,⟨(R Z1116 u24 24),Z5110,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1948,(R (R Z6328 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u49 Z2895 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u88 Z389 88),Z4324,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1336,(R Z5325 u84 84),Z1336,Z1336⟩,⟨Z2220,Z6562,Z2220,Z2220⟩,⟨Z3209,(R Z7731 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z562,(R Z4768 u84 84),Z562,Z562⟩,⟨(R (R Z1463 u84 84) u124 124),Z5575,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6807,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z907,Z4974,Z907,Z907⟩,⟨(R Z1791 u39 39),Z6152,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z288,Z4130,Z288,Z288⟩,⟨Z1146,Z5178,Z1146,Z1146⟩,⟨Z1976,Z6362,Z1976,Z1976⟩,⟨(R Z2994 u124 124),Z7495,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z471,(R (R Z4396 u42 42) u106 106),Z471,Z471⟩,⟨Z1358,(R Z5384 u84 84),Z1358,Z1358⟩,⟨(R u60 Z2252 60),Z6620,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3328,(R Z7847 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4804,Z593,Z593⟩,⟨(R u93 Z1493 93),(R (R Z5687 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2472,(R (R Z6935 u16 16) u80 80),Z2472,Z2472⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R (R Z5036 u42 42) u106 106),Z979,Z979⟩,⟨(R u100 Z1853 100),Z6216,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2745 56),(R (R Z7437 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4192 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1182 88),Z5217,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2029 103),Z6422,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3051 u127 127),(R Z7538 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4600,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1391,Z5438,Z1391,Z1391⟩,⟨(R u109 Z2318 109),Z6680,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3384⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4869 u42 42) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5962,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z6968,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4887 u42 42) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z5978,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2517 113),Z7012,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z158,Z3979,Z158,Z158⟩,⟨(R Z985 u84 84),Z5049,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1858 100),(R (R Z6234 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2759,(R (R Z7442 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z331,Z4200,Z331,Z331⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,⟨(R u56 Z2050 56),Z6434,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3061 60),(R Z7551 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z519,(R (R Z4651 u42 42) u106 106),Z519,Z519⟩,⟨Z1401,Z5449,Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R Z6706 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z742,Z4925,Z742,Z742⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R Z6041 u16 16) u80 80),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u113 Z2550 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,(R Z5083 u84 84),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2829 103),(R (R Z7464 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z357,(R Z4268 u84 84),Z357,Z357⟩,⟨Z1309,(R (R Z5293 u42 42) u106 106),Z1309,Z1309⟩,⟨Z2191,(R Z6532 u64 64),Z2191,Z2191⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7622 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4744 u42 42) u106 106),Z548,Z548⟩,⟨(R u60 Z1422 60),Z5526,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2364 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6098 u64 64),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2590 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,(R (R Z4093 u42 42) u106 106),Z270,Z270⟩,⟨(R u88 Z1122 88),Z5129,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1961,(R (R Z6338 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u113 Z2933 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,(R (R Z4343 u42 42) u106 106),Z406,Z406⟩,⟨Z1344,(R Z5335 u84 84),Z1344,Z1344⟩,⟨Z2225,Z6578,Z2225,Z2225⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7779,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z569,Z4775,Z569,Z569⟩,⟨(R u29 Z1475 29),Z5620,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,Z6834,Z2435,Z2435⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),Z4986,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1800 100),Z6180,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z294,Z4144,Z294,Z294⟩,⟨(R Z1169 u24 24),(R Z5199 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2011 103),Z6384,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7516,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z486,Z4424,Z486,Z486⟩,⟨Z1368,(R (R (R Z5401 u42 42) u84 84) u106 106),Z1368,Z1368⟩,⟨(R u100 Z2286 100),Z6642,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3337⟩,⟨⟨Z601,Z4814,Z601,Z601⟩,⟨(R u93 Z1499 93),(R (R Z5797 u42 42) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2484 u80 80),(R (R Z6941 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),Z4906,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6002,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,(R (R Z7053 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z166 u36 36),Z3984,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z992,Z5061,Z992,Z992⟩,⟨(R u100 Z1862 100),Z6266,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2778,(R (R Z7448 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4228 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u96 (R u88 Z1235 88) 96),Z5241,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R u103 (R u100 Z2061 100) 103),(R Z6448 u64 64),(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R u60 Z3068 60),(R Z7560 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z529,(R (R Z4666 u42 42) u106 106),Z529,Z529⟩,⟨Z1406,Z5479,Z1406,Z1406⟩,⟨(R u109 Z2328 109),Z6726,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z748 u16 16),Z4932,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6058,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2554 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1076 93),(R (R Z5095 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R (R Z6316 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u56 Z2843 56),(R (R Z7468 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4296 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1322,Z5305,Z1322,Z1322⟩,⟨Z2199,Z6544,Z2199,Z2199⟩,⟨Z3195,Z7707,Z3195,Z3195⟩⟩,⟨⟨Z555,Z4751,Z555,Z555⟩,⟨(R u60 Z1429 60),Z5553,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2383 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z4961,Z883,Z883⟩,⟨(R u100 Z1751 100),Z6114,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2603 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z4100,Z277,Z277⟩,⟨(R u88 Z1132 88),(R (R Z5158 u42 42) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1967,(R (R Z6344 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u60 Z2950 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R (R (R Z5345 u42 42) u84 84) u106 106),Z1349,Z1349⟩,⟨Z2238,Z6592,Z2238,Z2238⟩,⟨Z3318,(R Z7811 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z579,(R Z4786 u84 84),Z579,Z579⟩,⟨(R u93 Z1485 93),(R (R Z5636 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z4996,Z936,Z936⟩,⟨(R u100 Z1846 100),Z6192,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2714 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,(R (R Z4163 u42 42) u106 106),Z298,Z298⟩,⟨(R Z1173 u24 24),(R Z5206 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2021 103),(R Z6398 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3041,(R Z7521 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z497,Z4492,Z497,Z497⟩,⟨Z1380,Z5422,Z1380,Z1380⟩,⟨(R u45 Z2303 45),Z6656,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3352⟩,⟨⟨Z611,Z4824,Z611,Z611⟩,⟨(R u29 Z1508 29),Z5809,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z715,(R (R Z4914 u42 42) u106 106),Z715,Z715⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6012,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2526 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 Z176 100),Z4004,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z999,Z5068,Z999,Z999⟩,⟨(R u100 Z1866 100),Z6288,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2782 u120 120),(R (R Z7454 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4236,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),(R (R Z5251 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2069 100),Z6506,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7582,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z539,Z4733,Z539,Z539⟩,⟨Z1410,Z5494,Z1410,Z1410⟩,⟨(R u45 Z2333 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R Z4940 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6070,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z7208,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z4064,Z258,Z258⟩,⟨Z1091,Z5106,Z1091,Z1091⟩,⟨Z1943,(R (R Z6322 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7472 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),Z4316,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1329,(R (R (R Z5320 u42 42) u84 84) u106 106),Z1329,Z1329⟩,⟨Z2214,Z6556,Z2214,Z2214⟩,⟨Z3206,(R Z7722 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z559,Z4755,Z559,Z559⟩,⟨Z1442,(R (R Z5567 u42 42) u106 106),Z1442,Z1442⟩,⟨(R u45 Z2395 45),Z6800,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨Z900,Z4970,Z900,Z900⟩,⟨(R (R Z1787 u36 36) u39 39),Z6142,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z284,Z4124,Z284,Z284⟩,⟨(R u88 Z1136 88),(R (R Z5172 u42 42) u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1973,Z6352,Z1973,Z1973⟩,⟨Z2979,Z7491,Z2979,Z2979⟩⟩,⟨⟨Z455,Z4374,Z455,Z455⟩,⟨Z1355,(R Z5357 u84 84),Z1355,Z1355⟩,⟨Z2242,Z6606,Z2242,Z2242⟩,⟨Z3323,Z7840,Z3323,Z3323⟩⟩,⟨⟨(R Z588 u16 16),(R Z4794 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1489 93),Z5674,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2466,Z6927,Z2466,Z2466⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z959,Z5023,Z959,Z959⟩,⟨(R u100 Z1850 100),Z6208,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2731,(R (R Z7434 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z305,Z4182,Z305,Z305⟩,⟨(R u88 Z1179 88),Z5213,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2026 103),Z6412,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7533,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4594 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1388,Z5434,Z1388,Z1388⟩,⟨(R u109 Z2315 109),Z6668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3373⟩,⟨⟨(R Z616 u80 80),Z4840,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5855,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),(R Z4921 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),Z6024,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4023 u42 42) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1009,(R Z5076 u84 84),Z1009,Z1009⟩,⟨(R u100 Z1870 100),(R (R Z6300 u16 16) u80 80),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2787,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),(R Z4258 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1292 93),Z5279,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6516,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7616,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z544,Z4737,Z544,Z544⟩,⟨Z1415,Z5515,Z1415,Z1415⟩,⟨(R u109 Z2357 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4947 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6084,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z7291 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z264,Z4075,Z264,Z264⟩,⟨(R Z1117 u24 24),Z5118,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1949,(R (R Z6330 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u49 Z2902 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4334,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1337,(R Z5327 u84 84),Z1337,Z1337⟩,⟨Z2221,Z6564,Z2221,Z2221⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7732 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z563,Z4769,Z563,Z563⟩,⟨(R u29 Z1468 29),Z5579,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),Z6812,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,Z4977,Z908,Z908⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6158,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2617 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z4132,Z290,Z290⟩,⟨Z1148,Z5185,Z1148,Z1148⟩,⟨(R u103 Z2004 103),Z6366,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7496,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z476,Z4397,Z476,Z476⟩,⟨Z1359,(R Z5385 u84 84),Z1359,Z1359⟩,⟨(R u60 Z2261 60),Z6624,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3329,(R Z7851 u64 64),Z3329,Z3329⟩⟩,⟨⟨Z594,(R (R Z4806 u42 42) u106 106),Z594,Z594⟩,⟨(R u93 Z1494 93),(R (R Z5688 u42 42) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,(R (R Z6936 u16 16) u80 80),Z2473,Z2473⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R (R Z5037 u42 42) u106 106),Z980,Z980⟩,⟨(R u100 Z1854 100),Z6220,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2748 56),(R (R Z7438 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4194,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1184 88),Z5220,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2030,Z6424,Z2030,Z2030⟩,⟨(R u60 Z3054 60),Z7546,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4603,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z6688 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4871,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5966,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),Z6986,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4889,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5986,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R Z7015 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3980,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z986 u84 84),(R Z5057 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1859 100),(R (R Z6236 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2769,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z332,Z4219,Z332,Z332⟩,⟨Z1200,Z5233,Z1200,Z1200⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6436,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R u60 Z3062 60),Z7552,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z522,(R (R Z4652 u42 42) u106 106),Z522,Z522⟩,⟨Z1402,(R (R Z5474 u42 42) u106 106),Z1402,Z1402⟩,⟨(R u109 Z2324 109),(R Z6708 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z745 u16 16),Z4928,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z6042 u16 16) u80 80),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2551 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4050,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),(R Z5086 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R (R Z6312 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2832 103),(R (R Z7465 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,(R Z4278 u84 84),Z360,Z360⟩,⟨Z1316,(R (R Z5296 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2193,Z6536,Z2193,Z2193⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7631 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z550,Z4745,Z550,Z550⟩,⟨(R u60 Z1423 60),Z5527,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2365 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4957,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1735 u36 36),Z6102,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2591 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z271,(R (R Z4095 u42 42) u106 106),Z271,Z271⟩,⟨(R u88 Z1124 88),(R (R Z5131 u42 42) u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1962,(R (R Z6340 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u113 Z2934 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4344 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R Z5338 u84 84),Z1345,Z1345⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨(R u96 Z3306 96),Z7803,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z573,(R (R Z4777 u42 42) u106 106),Z573,Z573⟩,⟨(R u29 Z1477 29),Z5623,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2446,(R Z6838 u64 64),Z2446,Z2446⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),Z4989,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1808 103),Z6182,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z295,Z4154,Z295,Z295⟩,⟨(R Z1170 u24 24),(R (R (R Z5201 u42 42) u84 84) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2013 103),Z6386,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7517,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z488,(R (R Z4443 u42 42) u106 106),Z488,Z488⟩,⟨Z1369,(R Z5403 u84 84),Z1369,Z1369⟩,⟨(R (R Z2291 u106 106) u124 124),Z6644,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3339⟩,⟨⟨Z605,Z4817,Z605,Z605⟩,⟨(R u29 Z1505 29),(R (R Z5800 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),(R (R Z6942 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),Z4907,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z6004,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z7057,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z167 u36 36),(R Z3988 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z993,Z5064,Z993,Z993⟩,⟨(R u100 Z1863 100),Z6270,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2779,(R (R Z7451 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z336 103),Z4229,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5242,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u103 (R u100 Z2063 100) 103),Z6494,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨(R u60 Z3072 60),(R Z7563 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z530,(R (R Z4667 u42 42) u106 106),Z530,Z530⟩,⟨Z1407,(R (R Z5488 u42 42) u106 106),Z1407,Z1407⟩,⟨Z2329,Z6732,Z2329,Z2329⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z750,Z4935,Z750,Z750⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6060,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2555 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,(R Z4060 u84 84),Z244,Z244⟩,⟨(R u93 Z1077 93),Z5096,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R (R Z6318 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u56 Z2846 56),(R (R Z7469 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4306 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1323,(R Z5313 u84 84),Z1323,Z1323⟩,⟨Z2210,Z6546,Z2210,Z2210⟩,⟨Z3196,Z7708,Z3196,Z3196⟩⟩,⟨⟨Z556,(R Z4752 u84 84),Z556,Z556⟩,⟨(R u60 Z1433 60),Z5554,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,Z4964,Z894,Z894⟩,⟨(R Z1763 u106 106),Z6126,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2604 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z4104,Z281,Z281⟩,⟨(R u88 Z1133 88),Z5159,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1969,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1969,Z1969⟩,⟨Z2953,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R Z5346 u84 84),Z1350,Z1350⟩,⟨Z2239,Z6596,Z2239,Z2239⟩,⟨Z3319,(R Z7826 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z580,(R Z4787 u84 84),Z580,Z580⟩,⟨(R u93 Z1486 93),Z5638,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6882 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,Z4997,Z941,Z941⟩,⟨(R u100 Z1847 100),Z6200,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2719 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z299,(R (R Z4164 u42 42) u106 106),Z299,Z299⟩,⟨(R u88 Z1175 88),Z5208,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2022 103),(R Z6400 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3045,Z7522,Z3045,Z3045⟩⟩,⟨⟨Z499,Z4496,Z499,Z499⟩,⟨Z1381,(R (R Z5424 u42 42) u106 106),Z1381,Z1381⟩,⟨(R (R u45 Z2312 45) u61 61),Z6658,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3357⟩,⟨⟨(R Z612 u80 80),Z4829,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5838 u42 42) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z6946,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),Z4915,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6018,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2527 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z178,Z4016,Z178,Z178⟩,⟨Z1003,Z5071,Z1003,Z1003⟩,⟨(R u100 Z1867 100),(R (R Z6294 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2783 u120 120),(R (R Z7455 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z343,Z4248,Z343,Z343⟩,⟨(R u93 Z1281 93),Z5252,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2071,Z6508,Z2071,Z2071⟩,⟨(R (R u60 Z3077 60) u64 64),Z7583,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z541,Z4734,Z541,Z541⟩,⟨Z1411,Z5501,Z1411,Z1411⟩,⟨(R u45 Z2337 45),Z6776,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),(R Z4943 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6074,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z7209,Z2575,Z2575⟩⟩,⟨⟨Z261,Z4065,Z261,Z261⟩,⟨Z1095,(R (R Z5108 u42 42) u106 106),Z1095,Z1095⟩,⟨Z1945,(R (R Z6324 u16 16) u80 80),Z1945,Z1945⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z383,Z4318,Z383,Z383⟩,⟨Z1330,(R Z5321 u84 84),Z1330,Z1330⟩,⟨Z2217,Z6558,Z2217,Z2217⟩,⟨Z3207,(R Z7726 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z560,(R (R Z4761 u42 42) u106 106),Z560,Z560⟩,⟨(R u96 Z1445 96),(R (R Z5570 u42 42) u106 106),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6801,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z904,(R (R Z4972 u42 42) u106 106),Z904,Z904⟩,⟨(R (R Z1788 u36 36) u39 39),Z6146,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,(R Z4126 u84 84),Z286,Z286⟩,⟨(R u88 Z1137 88),(R (R Z5173 u42 42) u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1974,Z6358,Z1974,Z1974⟩,⟨Z2990,Z7492,Z2990,Z2990⟩⟩,⟨⟨Z459,Z4386,Z459,Z459⟩,⟨Z1356,(R Z5358 u84 84),Z1356,Z1356⟩,⟨(R u60 Z2248 60),Z6608,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3325,(R Z7841 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z590 u16 16),Z4799,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1490 93),Z5675,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,(R (R Z6932 u16 16) u80 80),Z2467,Z2467⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z5024,Z960,Z960⟩,⟨(R u100 Z1851 100),Z6210,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2734,(R (R Z7435 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z308,Z4184,Z308,Z308⟩,⟨(R u88 Z1180 88),(R (R Z5215 u42 42) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2027 103),Z6414,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z3049 u124 124),Z7536,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4595 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1389,(R (R Z5436 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u109 Z2316 109),(R Z6672 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3380⟩,⟨⟨(R Z617 u80 80),(R (R Z4842 u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5954,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2510 113),Z6952,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z722,Z4922,Z722,Z722⟩,⟨(R u93 Z1593 93),(R Z6026 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,(R (R Z4024 u42 42) u106 106),Z194,Z194⟩,⟨(R Z1011 u24 24),(R Z5079 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1871,(R (R Z6306 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7461 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z347,(R Z4260 u84 84),Z347,Z347⟩,⟨(R u93 Z1293 93),Z5280,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6518,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7617 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z545,Z4738,Z545,Z545⟩,⟨Z1416,Z5516,Z1416,Z1416⟩,⟨(R u109 Z2358 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3458⟩⟩,⟨⟨⟨Z61,Z3769,Z61,Z61⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4950 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6092,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z265,Z4076,Z265,Z265⟩,⟨(R Z1118 u24 24),(R (R Z5120 u42 42) u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1953,(R (R Z6332 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u113 Z2921 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 Z395 88),Z4336,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1341,(R Z5331 u84 84),Z1341,Z1341⟩,⟨Z2222,(R Z6568 u64 64),Z2222,Z2222⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7742,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z564,Z4770,Z564,Z564⟩,⟨(R u29 Z1470 29),Z5593,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6813,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z926,Z4982,Z926,Z926⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z6174 u16 16) u80 80),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2628,(R (R Z7405 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z291,Z4134,Z291,Z291⟩,⟨Z1160,(R Z5193 u84 84),Z1160,Z1160⟩,⟨(R u103 Z2007 103),Z6368,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7500 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z482 u42 42),Z4400,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1360,(R Z5388 u84 84),Z1360,Z1360⟩,⟨(R u100 Z2273 100),Z6630,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3331,(R Z7852 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z595,Z4808,Z595,Z595⟩,⟨(R u93 Z1495 93),Z5693,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2475,(R (R Z6938 u16 16) u80 80),Z2475,Z2475⟩,Z3574⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z982,(R (R Z5040 u42 42) u106 106),Z982,Z982⟩,⟨(R u100 Z1855 100),Z6224,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2749 56),(R (R Z7439 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z328,Z4195,Z328,Z328⟩,⟨Z1186,Z5226,Z1186,Z1186⟩,⟨(R u56 Z2044 56),Z6426,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3055 60),Z7548,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨Z1395,Z5445,Z1395,Z1395⟩,⟨(R u109 Z2320 109),Z6692,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3392⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4874,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6987,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31701 ok31701)
