import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 9002749780780306956310) (lf 57349)) (node (lf 22542605918217) (lf 14228676692) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 9298059827641410191404) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 1130511268139532302) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1122313) (lf 3342681) (lf 1071947978161717286) (lf 1122313)) (node (lf 11745419407) (lf 810743593928343568) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 9150548926545760272430) (lf 1761367) (lf 1761367)) (node (lf 16175145169) (lf 135250333057080) (lf 16175145169) (lf 16175145169))) (node (node (lf 1224988445433233416) (lf 3441023) (lf 1108013059601662022) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 1135043453861691408) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523620447) (lf 8265096208204882935862) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672243) (lf 7231871349203642138632) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 4093812749) (lf 1134999476013858856) (lf 4093812749) (lf 4093812749)) (node (lf 8523358271) (lf 9297969753449839362088) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 123159664394326) (lf 16443547813) (lf 16443547813)) (node (lf 17114783935) (lf 738668408912248846) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1597575) (lf 3391789) (lf 1062931982679851030) (lf 1597575)) (node (lf 11342766217) (lf 16912449603) (lf 11342766217) (lf 11342766217)) (node (lf 14027415695) (lf 9150548925446248644652) (lf 14027415695) (lf 14027415695)) (node (lf 1135037413930598572) (lf 1130538756333289492) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 110512261111941) (lf 3309923) (lf 9076861025044543668262) (lf 110512261111941)) (node (lf 16107536552) (lf 954862082686615568) (lf 16107536552) (lf 16107536552)) (node (lf 6510272597) (lf 900818886352961588) (lf 6510272597) (lf 6510272597)) (node (lf 68727329415221) (lf 138004279394374) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5704425477) (lf 109964249595920) (lf 5704425477) (lf 5704425477)) (node (lf 35737953542185) (lf 810734798640676894) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321425) (lf 1117002666804314176) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968363734) (lf 8560172030501967134728) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1335331) (lf 95668450885678) (lf 1335331) (lf 1335331)) (node (lf 175926223028284) (lf 116559507521576) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 9150548947436481200212) (lf 15638257831) (lf 15638257831)) (node (lf 139654890127584) (lf 1071934784022298638) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 8781397866791225835556) (lf 4630683653)) (node (lf 11745452171) (lf 1135024766928781398) (lf 11745452171) (lf 11745452171)) (node (lf 1513262256791027728) (lf 9297969756748374245422) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 140203907735727) (lf 137999715713060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3020005387) (lf 3211631) (lf 1062963868517138488) (lf 3020005387)) (node (lf 64325255864357) (lf 524304) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007709) (lf 123157382692916) (lf 1007709) (lf 1007709)) (node (lf 134706483601589) (lf 1130538761970434152) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371463) (lf 810737553727979550) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548443) (lf 109961766567966) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 1117010363385823296) (lf 1876163) (lf 1876163)) (node (lf 13872496543863466164280) (lf 9076437672385918910476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413531813) (lf 1080962877555081268) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 9150666016837537234984) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803303) (lf 1130485978969063432) (lf 136905372803303) (lf 136905372803303)) (node (lf 3514795) (lf 9002749779680795328532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1098968476817080356) (lf 2617319431)) (node (lf 15906218149) (lf 10603446288) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 109962840309806) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 1130531060959739942) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 25840603750407) (lf 3309943) (lf 1071964470836248644) (lf 25840603750407)) (node (lf 1499191) (lf 16107044880) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 1008906378532094006) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 7231790284410349322248) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429905047) (lf 810740302842593320) (lf 14429905047) (lf 14429905047)) (node (lf 532541) (lf 9298122870339612098590) (lf 532541) (lf 532541)) (node (lf 7047258149) (lf 9371900862525073948744) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 1107962482066391052) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811084653856798556166) (lf 1335360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 8264952087519248678956) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 1130537656016338952) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490065) (lf 882786895523250196) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 286727) (lf 3260709) (lf 7674593214670058078230) (lf 286727)) (node (lf 57727112241161) (lf 14362894422) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 123156845821996) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144620) (lf 1062934733740933134) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 40133315338245) (lf 3539291) (lf 8781532975879558823974) (lf 40133315338245)) (node (lf 96218744414351) (lf 11677319184) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839052823) (lf 9371954891426951331886) (lf 5839052823) (lf 5839052823)) (node (lf 7986913395) (lf 936856485035114564) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 10939293712) (lf 8781695128555888640080) (lf 1543675923)) (node (lf 855784546461073558) (lf 92369580261406) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523603999) (lf 9371900852629469298742) (lf 8523603999) (lf 8523603999)) (node (lf 140204444672215) (lf 8781397851398063046664) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1279072875734794252) (lf 94568939257900) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228243487) (lf 8855256902879259574312) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 139652339056726) (lf 7449944167) (lf 7449944167)) (node (lf 17114833137) (lf 9076536752677232869390) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1335443) (lf 3457327) (lf 8560226081394077073430) (lf 1335443)) (node (lf 15637749925) (lf 17046683715) (lf 15637749925) (lf 15637749925)) (node (lf 16040845455) (lf 9371954890327439704108) (lf 16040845455) (lf 16040845455)) (node (lf 62129856929839) (lf 1130511268676403222) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1006739467) (lf 3211625) (lf 107756837699640) (lf 1006739467)) (node (lf 12282405043) (lf 1135006070465789968) (lf 12282405043) (lf 12282405043)) (node (lf 8120967255) (lf 1080962874132135988) (lf 8120967255) (lf 8120967255)) (node (lf 66528306044981) (lf 138005084799046) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14295408787) (lf 1597456) (lf 14295408787) (lf 14295408787)) (node (lf 11511308765289750364200) (lf 9150395795362336374814) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843421) (lf 16107044928) (lf 1843421) (lf 1843421)) (node (lf 9372063017957162926262) (lf 1044909887320539144) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 417827) (lf 1008901984982138926) (lf 417827) (lf 417827)) (node (lf 581699) (lf 136350717116456) (lf 581699) (lf 581699)) (node (lf 1108016365787996326) (lf 9298167936022699835476) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3187075) (lf 9076734911060837531662) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 90164651556900) (lf 11074084997)) (node (lf 1417261) (lf 1117015863829921888) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 7822239238048180518958) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 1130531060825522212) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 1062977062656868408) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 138546787123216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827037) (lf 139650057355316) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 1108015261108060268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256777031044682629126) (lf 10603749406) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564827) (lf 9298059819944828796958) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 1144037459110920256) (lf 1892547) (lf 1892547)) (node (lf 16712114409) (lf 7674521151578461880332) (lf 16712114409) (lf 16712114409))) (node (node (lf 125906229502117) (lf 100066497396790) (lf 125906229502117) (lf 125906229502117)) (node (lf 954873085387358340) (lf 95669054717996) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835915945) (lf 85221278416904) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178761) (lf 747678906701889556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 8781587017975575740452) (lf 4764852231)) (node (lf 1433647) (lf 900812289282998288) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 116559910174766) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 1130537658029604902) (lf 16175194349) (lf 16175194349))) (node (node (lf 96217938911371) (lf 3449251) (lf 8707800059272789360708) (lf 96217938911371)) (node (lf 65424767508503) (lf 963886874261880848) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 7896107283534492270646) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511255) (lf 6124994647185017716744) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100615985488007) (lf 900812295390167080) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 9372026940224896368670) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 9298167929425630068808) (lf 7852564549) (lf 7852564549)) (node (lf 16980549853) (lf 1107962482066505740) (lf 16980549853) (lf 16980549853))) (node (node (lf 127005338443943) (lf 117658683621440) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 100067101294636) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579047833768) (lf 1130494775330652172) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293461) (lf 1098959680724058132) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 82468070162454) (lf 1106053)) (node (lf 57728185999369) (lf 16107044899) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249731208) (lf 139649520484396) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127639725) (lf 137998641856532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 1062940778772873254) (lf 79791760605864921497911300)) (node (lf 16174669997) (lf 1080959575597105168) (lf 16174669997) (lf 16174669997)) (node (lf 65426780905495) (lf 9298276001523035996206) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1062957274601717828) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 89620801110032) (lf 9076861061328427384936) (lf 12013723795)) (node (lf 1107989974220062870) (lf 8264916051025648255006) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827031) (lf 9150593966940080570422) (lf 1827031) (lf 1827031)) (node (lf 136905775308983) (lf 74771488768008) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1288081174635470870) (lf 963864889196724268) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819292319) (lf 109962437656616) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 139653010145376) (lf 7986864231) (lf 7986864231)) (node (lf 17114734817) (lf 882783596854050830) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 872488965) (lf 3424565) (lf 9076861016248450646038) (lf 872488965)) (node (lf 1400875) (lf 1080980471888609364) (lf 1400875) (lf 1400875)) (node (lf 1071978771065159822) (lf 9372062976718496792620) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438324271) (lf 1130533258909286422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9597722763) (lf 3342697) (lf 1107993268392067128) (lf 9597722763)) (node (lf 16308953267) (lf 12214255632) (lf 16308953267) (lf 16308953267)) (node (lf 8120868937) (lf 7896107282434980642868) (lf 8120868937) (lf 8120868937)) (node (lf 112434676557187077582389332) (lf 1130533262801600592) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295670933) (lf 117660831105040) (lf 14295670933) (lf 14295670933)) (node (lf 499755) (lf 100066161770526) (lf 499755) (lf 499755)) (node (lf 942181) (lf 963886874261880896) (lf 942181) (lf 942181)) (node (lf 66528440393785) (lf 1107960283043250184) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1466531) (lf 1144009973803499566) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8265096200508301541416) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 9298167937122211463254) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260675) (lf 675621311724306452) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 1071946878650089508) (lf 13221601413)) (node (lf 11068532865973856059428) (lf 1117024659922944112) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167571) (lf 9150404811357684154414) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 1130538757407031332) (lf 17114718383) (lf 17114718383))) (node (node (lf 11543879818) (lf 3195253) (lf 1071986461069115448) (lf 11543879818)) (node (lf 103915996881045) (lf 963880277192015888) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 9298113875234985246772) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 1130538762373087342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546515) (lf 1080953531370700830) (lf 10671546515) (lf 10671546515)) (node (lf 2056371) (lf 123155906297886) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 117661166649416) (lf 1925283) (lf 1925283)) (node (lf 1007731) (lf 7674584201973245181964) (lf 1007731) (lf 1007731))) (node (node (lf 8412526037914533249156) (lf 1008906378532012067) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687883271) (lf 8855220876281263800364) (lf 56630687883271) (lf 56630687883271)) (node (lf 132506789388457) (lf 85221278531592) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178765) (lf 882786895388934164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79187223900077411688054791) (lf 3293515) (lf 9076843009546522525732) (lf 79187223900077411688054791)) (node (lf 61026049777679) (lf 1144006672784883728) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 136351119769646) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194321) (lf 16844898360) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671480967) (lf 3391869) (lf 9003083072441500418116) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 1135023662652096528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761941) (lf 9371846809433940754486) (lf 761941) (lf 761941)) (node (lf 69826975260727) (lf 738665109437841416) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237141) (lf 954870334661230632) (lf 1237141) (lf 1237141)) (node (lf 12685058221) (lf 7379481348182792060968) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 9372062992111659581512) (lf 15906709733) (lf 15906709733)) (node (lf 69826975227967) (lf 9076861010750892507148) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 127005875364007) (lf 138549404860480) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 954857684640202796) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 1130531059214909452) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 9076897043945958047764) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1098960780235571222) (lf 1597573)) (node (lf 10920940896786378424328) (lf 16644333688) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1486246156182241290) (lf 9150539918246993887276) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1135039063399416036) (lf 1062934734143586324) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11342520455) (lf 3162467) (lf 8560226090190170095654) (lf 11342520455)) (node (lf 131953073684648) (lf 819754091852234768) (lf 131953073684648) (lf 131953073684648)) (node (lf 1108007568553951382) (lf 100067638165556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16309182643) (lf 1130538759554515012) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 100066497314832) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 7895990176750040891422) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826975) (lf 954873077803057216) (lf 1826975) (lf 1826975)) (node (lf 140204310323415) (lf 1098953083654176776) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12819095695) (lf 1135001675037114412) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 8855337967672552390696) (lf 17114325151) (lf 17114325151)) (node (lf 7986798631) (lf 138555109113976) (lf 7986798631) (lf 7986798631)) (node (lf 16712081633) (lf 882783596988366862) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 747687702794911780) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1080981571400237142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 98967723868206) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541540398) (lf 1130494776941264932) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 13624500363) (lf 3260781) (lf 130849266253880) (lf 13624500363)) (node (lf 31339638579237) (lf 1080963973643681808) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549304248285167688) (lf 9298059832039456702516) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905641320661) (lf 1062977065811017832) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 30238650327059) (lf 136350381572112) (lf 30238650327059) (lf 30238650327059)) (node (lf 11585104751533025017898) (lf 9371765731446508404766) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 106994141370981130044981282) (lf 1135023662652096576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8121131113) (lf 9003056017858387312648) (lf 8121131113) (lf 8121131113))) (node (node (lf 88255274414894044227608610) (lf 954862087988478004) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953868501719538221060) (lf 8265105207707556298792) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108807456308923179341512744) (lf 9298276029010826690656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326211) (lf 7231862348601457147924) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7674728330355460833316) (lf 7231862348606289805445)) (node (lf 11611234469) (lf 1144052854756982908) (lf 11611234469) (lf 11611234469)) (node (lf 14295916691) (lf 954858784151830574) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 91269867552806) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 17043571204107) (lf 3342709) (lf 1108016358136594488) (lf 17043571204107)) (node (lf 1098981675319574676) (lf 1144024264971190288) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 9298239976024551850036) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 9076428662987640897544) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282224791) (lf 1135014319085289502) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 139648580960286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 138551887888456) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 882782497342423052) (lf 2056427) (lf 2056427))) (node (node (lf 25841275035655) (lf 1135007172595253302) (lf 25841275035655) (lf 25841275035655)) (node (lf 98531217821732469624815622) (lf 810742495222071340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 1130531058946473992) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244303) (lf 1062930883168108564) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3178841) (lf 882796790993584166) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 1008900880973791248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1098999269653364884) (lf 8855392014166615818286) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175177961) (lf 129752774836280) (lf 16175177961) (lf 16175177961))) (node (node (lf 9346855575561) (lf 3539325) (lf 1098992666072973382) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 1135030259721961488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353237) (lf 131953610063926) (lf 16980353237) (lf 16980353237)) (node (lf 113039213253971786519593046) (lf 8560027915313891016712) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10067542152) (lf 1080956280485314600) (lf 10067542152) (lf 10067542152)) (node (lf 1564735) (lf 98967321215016) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 131955623329876) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 675618014128947214) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322021408760414342) (lf 13423370312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899512329) (lf 1135001672419377196) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 1130538755796418572) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 738672806958759958) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 9076536757075279380502) (lf 90117)) (node (lf 57727112241189) (lf 14362001443) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 9371846803936382615596) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930661) (lf 85221681184782) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 22541129293831) (lf 3359067) (lf 1098969576328593446) (lf 22541129293831)) (node (lf 16040452263) (lf 819750793317302288) (lf 16040452263) (lf 16040452263)) (node (lf 7986667603) (lf 9371909855430677545006) (lf 7986667603) (lf 7986667603)) (node (lf 1974505) (lf 138005219033144) (lf 1974505) (lf 1974505))) (node (node (lf 1225023080250851340) (lf 3473791) (lf 1108015258624950342) (lf 1225023080250851340)) (node (lf 105015642742935) (lf 1144052852273938448) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338079) (lf 8855392018564662329398) (lf 6510338079) (lf 6510338079)) (node (lf 136905775538391) (lf 747672309632122888) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 156134677839884) (lf 783720904101576748) (lf 156134677839884) (lf 156134677839884)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 131955757547606) (lf 15369543845) (lf 15369543845)) (node (lf 17114718399) (lf 7674584203072756809742) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1204363) (lf 3457325) (lf 1071939182068809750) (lf 1204363)) (node (lf 15637749927) (lf 16913031292) (lf 15637749927) (lf 15637749927)) (node (lf 14966988943) (lf 8855446056262632734764) (lf 14966988943) (lf 14966988943)) (node (lf 1135039063399366828) (lf 1130493676490096662) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 13490266249) (lf 3342691) (lf 9003083055948826001446) (lf 13490266249)) (node (lf 1466419) (lf 1008905279020367888) (lf 1466419) (lf 1466419)) (node (lf 5839167561) (lf 12080119860) (lf 5839167561) (lf 5839167561)) (node (lf 68727597867109) (lf 129752774836294) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5704687637) (lf 286736) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023605) (lf 98966650126366) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101321425) (lf 14227767360) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968363702) (lf 9002893888271801679880) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 303139) (lf 900815587817930787) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 117659019165736) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577847527) (lf 9298122900026426048596) (lf 16577847527) (lf 16577847527)) (node (lf 139654621692128) (lf 1098956382189174798) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 9002758795676143108132) (lf 4630814725)) (node (lf 15772016811) (lf 1144031966183538774) (lf 15772016811) (lf 15772016811)) (node (lf 1513271052884049936) (lf 9371756733043346669614) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175194287) (lf 936838892849070116) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957189) (lf 3244399) (lf 1071971067906097208) (lf 1140957189)) (node (lf 64325255864341) (lf 116553870213136) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007711) (lf 131953475846196) (lf 1007711) (lf 1007711)) (node (lf 139104933028069) (lf 1071986464089030764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 7896107270340352737310) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 1144031961552699456) (lf 1876131) (lf 1876131)) (node (lf 16712130805) (lf 7674512144379207122956) (lf 16712130805) (lf 16712130805))) (node (node (lf 99517145063557) (lf 1116991674574110772) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907571875973) (lf 9298275998224501112872) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 1130493675550572552) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 9076536755975767752724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1107975676206039076) (lf 4764803079)) (node (lf 12684992653) (lf 810740295393411088) (lf 12684992653) (lf 12684992653)) (node (lf 7852433477) (lf 7822320302841473335342) (lf 7852433477) (lf 7852433477)) (node (lf 1657386792662138960) (lf 1062940781927301158) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9961376916589078724614) (lf 3342711) (lf 1098986069003124804) (lf 9961376916589078724614)) (node (lf 31339772796967) (lf 16643981328) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 1080963973643763766) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 666607516339306504) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 819747502097350696) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 9371909846634584522782) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 8265105225299742343240) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 7674728317161321299980) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120682653817520134) (lf 548928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 9297969755648862617644) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 1130538755527983112) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178773) (lf 9076680871163843870740) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 8560036930209727168534) (lf 548871)) (node (lf 31338833158153) (lf 15033720928) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 131952938975276) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788193594314407980) (lf 1130485979774369812) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 40134926016521) (lf 3318163) (lf 9002893904764476096550) (lf 40134926016521)) (node (lf 131403384938639) (lf 954858784151683088) (lf 131403384938639) (lf 131403384938639)) (node (lf 7986667543) (lf 9150666020136072118318) (lf 7986667543) (lf 7986667543)) (node (lf 7986896947) (lf 1130517868833275972) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 100066497421366) (lf 9003056057440805912656) (lf 3422724115)) (node (lf 1107989974220161190) (lf 9371702681051725103134) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321431) (lf 8855401025763917086774) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672183) (lf 9002758780282980319240) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302559) (lf 900814494413422636) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 9150404808059149271080) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 131956428636256) (lf 7986815079) (lf 7986815079)) (node (lf 17114833121) (lf 747675607227482126) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1597587) (lf 3277107) (lf 9076734915458884042774) (lf 1597587)) (node (lf 128104447385737) (lf 17047249022) (lf 128104447385737) (lf 128104447385737)) (node (lf 130856783577290) (lf 9150666019036560490540) (lf 130856783577290) (lf 130856783577290)) (node (lf 69826572574823) (lf 137998776188950) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2885787659) (lf 3228009) (lf 936856480001851448) (lf 2885787659)) (node (lf 12148170899) (lf 1144013269854748688) (lf 12148170899) (lf 12148170899)) (node (lf 8120885321) (lf 1116991671687970868) (lf 8120885321) (lf 8120885321)) (node (lf 66528305913909) (lf 138005219033158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136283283) (lf 116553869975568) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511308769138242404392) (lf 9297969747952281223198) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843409) (lf 16643981376) (lf 1843409) (lf 1843409)) (node (lf 9372058511608756486326) (lf 1062924286098456584) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351843) (lf 1008913530592428078) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 138549740404776) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 9371954912317672259668) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 9076861011850404134926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 936838887815708708) (lf 13221568645)) (node (lf 59926403964941) (lf 1117015865977405536) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353737) (lf 7896026214343152943150) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 1062939682415673380) (lf 17114718439) (lf 17114718439))) (node (node (lf 94567463469188) (lf 3457393) (lf 1071984262045827128) (lf 94567463469188)) (node (lf 93091568025198314593337364) (lf 139646432968720) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 8265096207105371308084) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 1108015258960576620) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10256777044238822162438) (lf 13087522846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 9371846796239801221150) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 1117024657037197376) (lf 1892515) (lf 1892515)) (node (lf 136905708437736) (lf 9076473701182937939980) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6641602578041397330052) (lf 12215148598) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 7822203208151649861676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608430249) (lf 137997836550152) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211529) (lf 8560036929110215540756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 9002947946860493013028) (lf 2617434119)) (node (lf 25841409253391) (lf 11274616848) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 117659421818926) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194345) (lf 1107976778201088038) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671480971) (lf 3187075) (lf 9002947964452679057476) (lf 10671480971)) (node (lf 65424633258023) (lf 1008922871206674448) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 8265042165009354391606) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511223) (lf 675614714654539784) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118208171532423) (lf 900827139132686376) (lf 118208171532423) (lf 118208171532423)) (node (lf 499757) (lf 9298275992726942973982) (lf 499757) (lf 499757)) (node (lf 7852564517) (lf 9371954905720602493000) (lf 7852564517) (lf 7852564517)) (node (lf 9335178535360133824700) (lf 8560226075896518934540) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100616656707719) (lf 123156241842240) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 7822239236948668891180) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052578913616040) (lf 1130511268005314572) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162391) (lf 9002947938064399990804) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 936831191234314262) (lf 1138821)) (node (lf 10920724715757726105608) (lf 16107462768) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127556839309448) (lf 7896161321232462676012) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057823917) (lf 1130511268542185492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9740205152082650513412) (lf 3490145) (lf 1071947978161831974) (lf 9740205152082650513412)) (node (lf 16174669993) (lf 1116988373152940048) (lf 16174669993) (lf 16174669993)) (node (lf 135804116164759) (lf 9372080992216517935150) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 1130533261996294212) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 92369915805712) (lf 9076897090125446414440) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9150359766565317345310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 9298167919530025418806) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421719) (lf 936823494652919816) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1288081174635470862) (lf 1008900885470511148) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17114325175) (lf 7822320299542938452008) (lf 17114325175) (lf 17114325175)) (node (lf 7449927751) (lf 136355548954736) (lf 7449927751) (lf 7449927751)) (node (lf 16980582641) (lf 78070023651342) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 9076897045045469675542) (lf 1409359877)) (node (lf 3154485291) (lf 1117009266760155220) (lf 3154485291) (lf 3154485291)) (node (lf 130856783577230) (lf 9372080991117006307372) (lf 130856783577230) (lf 130856783577230)) (node (lf 69826438291503) (lf 1130534358420930582) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624254603) (lf 3178861) (lf 114354578571320) (lf 13624254603)) (node (lf 16308920467) (lf 954863182198259728) (lf 16308920467) (lf 16308920467)) (node (lf 8120967241) (lf 8265042163909842763828) (lf 8120967241) (lf 8120967241)) (node (lf 112434676557187077582258228) (lf 1130534362313244752) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117110136283269) (lf 123156241842192) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 7896026205547059920926) (lf 516147) (lf 516147)) (node (lf 827459) (lf 1008922871206674496) (lf 827459) (lf 827459)) (node (lf 8121147497) (lf 8560226073697495678984) (lf 8121147497) (lf 8121147497))) (node (node (lf 1351717) (lf 819754099167117364) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8855392010868080934952) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 9372026971011221946454) (lf 62129453998121) (lf 62129453998121)) (node (lf 3285391) (lf 9002686729286012026900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 1098968476816965668) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 1144046257687216240) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151123) (lf 9297978763947629002798) (lf 5839151123) (lf 5839151123)) (node (lf 9372026984762366017710) (lf 91269867438118) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 94567463469188) (lf 3228021) (lf 1099008059235991608) (lf 94567463469188)) (node (lf 134702322458773) (lf 1080973869248479248) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 9150593965840568942644) (lf 1827027) (lf 1827027)) (node (lf 139104664330421) (lf 1130538762775740532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 1116979577059827742) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 131951999451166) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 123158724870216) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 747674507715854348) (lf 2072827) (lf 2072827))) (node (node (lf 8412526040113556504708) (lf 1008906383028650038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 9150368781461153497132) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136904835899593) (lf 137997836664840) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195149) (lf 81368558534676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9076861023945032040484) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 810742494416699408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134704470204565) (lf 138550143057966) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974511) (lf 138002668585016) (lf 1974511) (lf 1974511))) (node (node (lf 11745222791) (lf 3416479) (lf 1044949469739221062) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 1144030862041055248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1024093) (lf 116560447045686) (lf 1024093) (lf 1024093)) (node (lf 69826975162455) (lf 7231862342004387381256) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10134659209) (lf 963862685005709347) (lf 10134659209) (lf 10134659209)) (node (lf 16980091061) (lf 6715425583125804515368) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 9372081006510169096264) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 6051198666989325418510) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6715398561535624495238) (lf 139648916504640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 1008900880973955116) (lf 5436416069) (lf 5436416069)) (node (lf 7449960523) (lf 1062934733606715404) (lf 7449960523) (lf 7449960523)) (node (lf 3391773) (lf 6125057705276382412822) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 1107967979624529942) (lf 1138823)) (node (lf 11342766245) (lf 16643981379) (lf 11342766245) (lf 11342766245)) (node (lf 1925323) (lf 9371900847131911159852) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167084) (lf 1130533258775068692) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13490004103) (lf 3195235) (lf 9076734924254977064998) (lf 13490004103)) (node (lf 131953073684648) (lf 98960341893136) (lf 131953073684648) (lf 131953073684648)) (node (lf 135254360342678) (lf 8264961099116549947444) (lf 135254360342678) (lf 135254360342678)) (node (lf 9224480056519836713138) (lf 114359611818054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556941843) (lf 10939269136) (lf 3556941843) (lf 3556941843)) (node (lf 35737953558569) (lf 8264925058224903012382) (lf 35737953558569) (lf 35737953558569)) (node (lf 17114587295) (lf 963880277192015936) (lf 17114587295) (lf 17114587295)) (node (lf 140204310323383) (lf 1107960283043135496) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8191210140077751713934) (lf 1144008874291871788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 9150485872852442087464) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 139654620758136) (lf 6912794663) (lf 6912794663)) (node (lf 1144052860462170336) (lf 936826793187917838) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 7674593222366639472676) (lf 2483134469)) (node (lf 11745468587) (lf 1117010366271782998) (lf 11745468587) (lf 11745468587)) (node (lf 53331750363153) (lf 7896017207143898185774) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 137999715598372) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 134148203790392) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 1116992771199516688) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956272712) (lf 9371846808334429126708) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905641320629) (lf 1130533264412213352) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47830836371475) (lf 138549404860432) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 10603724830) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 1144030862041055296) (lf 1892581) (lf 1892581)) (node (lf 66528306077753) (lf 9076861008551869251592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274378863047984037892) (lf 963869287243235380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 9150548923247225389096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 9372081019704308629600) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 738671707447132180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3260741) (lf 936838887815823396) (lf 1105927)) (node (lf 11611234445) (lf 1144052856904466556) (lf 11611234445) (lf 11611234445)) (node (lf 16309215443) (lf 963865983540789294) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 137999849930790) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17043571204103) (lf 3211639) (lf 1108019656671526968) (lf 17043571204103)) (node (lf 1098977826827436180) (lf 14227767312) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 9372062981116543303732) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 9076437670186895654920) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429708439) (lf 1144003926154002462) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 9150539910550412492830) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 139651399532616) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 76970512023564) (lf 2072701) (lf 2072701))) (node (node (lf 30239724199943) (lf 1135014320695902262) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504384708614) (lf 7379508371979579588652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803241) (lf 1062934733338279944) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375377) (lf 1071938082557067284) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 91264163184678) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1116987273641295888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098995421161226388) (lf 9150539919346505515054) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16175177937) (lf 138004547862584) (lf 16175177937) (lf 16175177937))) (node (node (lf 44531361898509) (lf 3359103) (lf 1107999865461932102) (lf 44531361898509)) (node (lf 93696104730988573316399126) (lf 1144037459110920208) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553499295956) (lf 136351656640566) (lf 138553499295956) (lf 138553499295956)) (node (lf 113039213253971786519461942) (lf 9002749773083725561864) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1302683) (lf 1080971124227833896) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 7822230227550390878248) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 136353669906516) (lf 15906676933) (lf 15906676933)) (node (lf 115457101795695841518534718) (lf 6125057700878335901710) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486322024707295297670) (lf 954873085252239432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 109962706092076) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1130484879860072462) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522845) (lf 7674584207470803320854) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 747680005273993238) (lf 155653)) (node (lf 31338833174537) (lf 14362632278) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 116559775957036) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722662957) (lf 137998239318030) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 40133315338247) (lf 3391835) (lf 1107976775717552166) (lf 40133315338247)) (node (lf 12819226767) (lf 95661806960656) (lf 12819226767) (lf 12819226767)) (node (lf 5839151127) (lf 9150593962542034059310) (lf 5839151127) (lf 5839151127)) (node (lf 16175145169) (lf 107762541969476) (lf 16175145169) (lf 16175145169))) (node (node (lf 1225023080250851336) (lf 3506559) (lf 1108019656671526982) (lf 1225023080250851336)) (node (lf 135802505322663) (lf 6715371534432717832222) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604055) (lf 9150539923744552026166) (lf 8523604055) (lf 8523604055)) (node (lf 136905775538359) (lf 7674593206973476683784) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 156136825651220) (lf 810742501865848876) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228309023) (lf 100066832859176) (lf 4228309023) (lf 4228309023)) (node (lf 9003074085041038983332) (lf 136353804124246) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9408965512754617893054) (lf 8560027918612425900046) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3359023) (lf 1098960780235685910) (lf 1335435)) (node (lf 128104447402121) (lf 17046683683) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040730767) (lf 9150593961442522431532) (lf 16040730767) (lf 16040730767)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999))) (node (node (lf 900812293645844612) (lf 3539301) (lf 9076870032243798425638) (lf 900812293645844612)) (node (lf 3691421747) (lf 1080962874132037648) (lf 3691421747) (lf 3691421747)) (node (lf 8120885333) (lf 954862082686713908) (lf 8120885333) (lf 8120885333)) (node (lf 68727597867093) (lf 138004547862598) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645083369476) (lf 1335312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 7822230222052832739358) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 14362001472) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968232630) (lf 9076680864566774104072) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 319523) (lf 11678277678) (lf 319523) (lf 319523)) (node (lf 175926223011896) (lf 123156577386536) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911015) (lf 9371909876321398472788) (lf 16040911015) (lf 16040911015)) (node (lf 138555110064352) (lf 1107963581578133518) (lf 138555110064352) (lf 138555110064352)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9076545771971115532324) (lf 9463472261)) (node (lf 15771984011) (lf 1080987066810892384) (lf 15771984011) (lf 15771984011)) (node (lf 15101206729) (lf 819750793988456494) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 936838890701586468) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020038157) (lf 3285391) (lf 1098992666072973368) (lf 3020038157)) (node (lf 64324987297813) (lf 123151745286160) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007691) (lf 136351522422836) (lf 1007691) (lf 1007691)) (node (lf 139104933028053) (lf 1099008061853302892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832446984199) (lf 89620801388574) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564851) (lf 8855337962174994251806) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 1117015860944044096) (lf 1925351) (lf 1925351)) (node (lf 136905775554793) (lf 6051207673089068548108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229469349) (lf 1135006073083625524) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182341) (lf 9372062974519473537064) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789404841) (lf 747682759421771784) (lf 132506789404841) (lf 132506789404841)) (node (lf 3358983) (lf 747678905762365460) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 8560226089090658467876) (lf 1543626759)) (node (lf 15906218125) (lf 819747494782369808) (lf 15906218125) (lf 15906218125)) (node (lf 5704818709) (lf 7896107279136445759534) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792527921232) (lf 1130533259983028262) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9961448974183116652550) (lf 3375481) (lf 1107993268392083524) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 16912449552) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 1116992771199598646) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511283) (lf 9002677715489687502856) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 118208171532435) (lf 92363272028195) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 9298167906335885885470) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 9150548940839411433544) (lf 7315693637) (lf 7315693637)) (node (lf 114852565098911132447113276) (lf 8560172032700990390284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952352403462) (lf 1597504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 9371756731943835041836) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 1130484879725854732) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195157) (lf 936830091722801172) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3326245) (lf 8707610882799672016918) (lf 548875)) (node (lf 57728185999397) (lf 15033172035) (lf 57728185999397) (lf 57728185999397)) (node (lf 127557309112516) (lf 136350985551916) (lf 127557309112516) (lf 127557309112516)) (node (lf 13429788193594314358828) (lf 1130493676355878932) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9740061023700435124228) (lf 3375457) (lf 936839987327451174) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 963865983540641808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 9298239972726016966702) (lf 65426781003799) (lf 65426781003799)) (node (lf 7718199347) (lf 1044942876092203076) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 1335363) (lf 9003074071839315427408) (lf 10134659219)) (node (lf 1107989974220161174) (lf 7379472335485979164702) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843423) (lf 9371909859828724056118) (lf 1843423) (lf 1843423)) (node (lf 136905775440087) (lf 9076545756577952743432) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1288063580368977934) (lf 11543085091) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341855) (lf 11274813480) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 136354475212896) (lf 7047274567) (lf 7047274567)) (node (lf 17114800369) (lf 747675608167006222) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 9003056025554968707094) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 963886881576763476) (lf 15637749897) (lf 15637749897)) (node (lf 122059750981774) (lf 9298239971626505338924) (lf 122059750981774) (lf 122059750981774)) (node (lf 62129856897071) (lf 1130531059885998102) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2885804043) (lf 3260777) (lf 1044942872669356088) (lf 2885804043)) (node (lf 16308936883) (lf 100059853537296) (lf 16308936883) (lf 16308936883)) (node (lf 6510256201) (lf 1135006070465888308) (lf 6510256201) (lf 6510256201)) (node (lf 68727329300533) (lf 1130531063778312272) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147925125) (lf 116561319460880) (lf 12147925125) (lf 12147925125)) (node (lf 516157) (lf 9371756724247253647390) (lf 516157) (lf 516157)) (node (lf 843877) (lf 16912449600) (lf 843877) (lf 843877)) (node (lf 2039929) (lf 1071931485487415304) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 1080959579020197934) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 139649252048936) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 9372026969911710318676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3219847) (lf 6051207677487115059220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 1044925280483213348) (lf 10000375941)) (node (lf 59926403915789) (lf 1135030262339436640) (lf 59926403915789) (lf 59926403915789)) (node (lf 131956429430984) (lf 8264961095818015064110) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773452463) (lf 1130534359360454692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9463480452) (lf 3482023) (lf 1099005860212703288) (lf 9463480452)) (node (lf 99517816152213) (lf 13422362640) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 8855392017465150701620) (lf 1810635) (lf 1810635)) (node (lf 136905641074869) (lf 1130538762238869612) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256777044239291965446) (lf 954852741804097566) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466539) (lf 116558836432926) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1135043453861691456) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 738667308461096972) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113757855906) (lf 954870335600754742) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 7895990184446622285868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803301) (lf 882790748243132424) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 9002758786880050085908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3162443) (lf 9076734923155465437220) (lf 4764917767)) (node (lf 61026049810471) (lf 1008898681950502928) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 123156980039726) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074449) (lf 1130538757541249062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 3219847) (lf 9003056050843736145988) (lf 11745222795)) (node (lf 65424633258007) (lf 1080980466318344208) (lf 65424633258007) (lf 65424633258007)) (node (lf 794717) (lf 9150485880549023481910) (lf 794717) (lf 794717)) (node (lf 66528440148023) (lf 675614715594063880) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782210711) (lf 11275624488) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 9372080983420424912926) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 9298239987019668127816) (lf 6778560549) (lf 6778560549)) (node (lf 2089087) (lf 9002947933666353479692) (lf 2089087) (lf 2089087))) (node (node (lf 127005875314855) (lf 131952334995520) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028807) (lf 8264961094718503436332) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 137998105100300) (lf 7449976939) (lf 7449976939)) (node (lf 3277079) (lf 9003056024455457079316) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1044917583901818902) (lf 1204357)) (node (lf 10920940896786378440740) (lf 16107044931) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 127557309112456) (lf 8265096202707324796972) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104396091565) (lf 137998641971220) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9740205152083120300038) (lf 3514795) (lf 1098969576328708134) (lf 9740205152083120300038)) (node (lf 16174653609) (lf 1135002771930857488) (lf 16174653609) (lf 16174653609)) (node (lf 135254830145746) (lf 819754092523339828) (lf 135254830145746) (lf 135254830145746)) (node (lf 16577880275) (lf 1130534361507938372) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 94560953065488) (lf 9076870070726705397868) (lf 14161436819)) (node (lf 35737953558581) (lf 9371720695450234617886) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038111) (lf 9371954895824997842998) (lf 14967038111) (lf 14967038111)) (node (lf 140204310421687) (lf 1044909887320424456) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960982613777367054) (lf 1080958479508570156) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 7896107275837910876200) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 138554572243056) (lf 7449927719) (lf 7449927719)) (node (lf 16980582625) (lf 1098956382189060110) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 747687701855387684) (lf 2483101701)) (node (lf 3154468875) (lf 1117009268907638868) (lf 3154468875) (lf 3154468875)) (node (lf 130856783528078) (lf 6715425586424339398702) (lf 130856783528078) (lf 130856783528078)) (node (lf 110621361578709332567834670) (lf 1130537656955863062) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11476787339) (lf 3195245) (lf 127550328717368) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 963870381587218448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900407449786155080) (lf 8855337974269622157364) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 112434528969722038816768052) (lf 1130537660848177232) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087049461892) (lf 123158389325840) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516139) (lf 8264961087021922041886) (lf 516139) (lf 516139)) (node (lf 942183) (lf 1080980466318344256) (lf 942183) (lf 942183)) (node (lf 66528440295481) (lf 9002947931467330224136) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 55528894308389) (lf 98966985769012) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 9150539916047970631720) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 9372062999808240975958) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293443) (lf 6125057704176870785044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 1107975676205924388) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 1135043456478969976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430150867) (lf 9371765740242601426990) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 137999849816102) (lf 1974385) (lf 1974385))) (node (node (lf 11543879812) (lf 3277173) (lf 1108015258624950328) (lf 11543879812)) (node (lf 846776247694688404) (lf 1117002666804314128) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 9298167918430513791028) (lf 1827019) (lf 1827019)) (node (lf 134705544077493) (lf 630578719320277000) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429642899) (lf 1116982328389730334) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 136350046027806) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 131954818023496) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 7674593209172499939340) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 1080963977066709046) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 9297942734051098345516) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835899561) (lf 1130517864806744072) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 936830091722686484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 9003083054849314373668) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 11543085072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1098999269653364932) (lf 139649654702126) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194321) (lf 127553751547960) (lf 16175194321) (lf 16175194321))) (node (node (lf 11745353871) (lf 3441021) (lf 1062963868517138502) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 1117010363385823248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 117659958689846) (lf 15101305045) (lf 15101305045)) (node (lf 69826975031351) (lf 738665110377365512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237129) (lf 963877533915988008) (lf 1237129) (lf 1237129)) (node (lf 16980091053) (lf 810740296198815784) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 117661971955796) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529086) (lf 666610814874189838) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486322024707362447522) (lf 13422362659) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 1080958476085624876) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 1130533258238197772) (lf 7449960491) (lf 7449960491)) (node (lf 3440925) (lf 738672806019235862) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 936831191234428950) (lf 1204359)) (node (lf 92919941079177) (lf 16644595832) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 8265105209906579554348) (lf 1663115) (lf 1663115)) (node (lf 1080994218402152620) (lf 1130534358286712852) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11342520453) (lf 3228003) (lf 8781695105466144456742) (lf 11342520453)) (node (lf 16107552940) (lf 900818886352863248) (lf 16107552940) (lf 16107552940)) (node (lf 135254830145686) (lf 8855256909476329340980) (lf 135254830145686) (lf 135254830145686)) (node (lf 2007157) (lf 138002668585030) (lf 2007157) (lf 2007157))) (node (node (lf 5704425491) (lf 109955994902544) (lf 5704425491) (lf 5704425491)) (node (lf 66524816023607) (lf 9371729702649489375262) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 1008916274136809536) (lf 1843297) (lf 1843297)) (node (lf 140204310192311) (lf 882780298453483528) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843359) (lf 810743601377476654) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 9298059825442386935848) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 139654889193596) (lf 16040927463) (lf 16040927463)) (node (lf 139654890193136) (lf 1044913185855422478) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 11611234443) (lf 1117010368419266646) (lf 11611234443) (lf 11611234443)) (node (lf 62127843385361) (lf 8264952088618760306734) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 1130511269615927332) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 3342701) (lf 135247849635896) (lf 1155085)) (node (lf 64324987412501) (lf 1135007169977434128) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248956256328) (lf 116560312827956) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 139104664576213) (lf 1130534363923857512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832446984211) (lf 139648916504592) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 963857187447767070) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 1008923970718318656) (lf 1925349) (lf 1925349)) (node (lf 8121131065) (lf 9076870015751124008968) (lf 8121131065) (lf 8121131065))) (node (node (lf 88255274414891845003001860) (lf 1008905283517022260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 9150593959243499175976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 129752774959212) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1044925280483328036) (lf 1006706695)) (node (lf 12684992677) (lf 810734797835190288) (lf 12684992677) (lf 12684992677)) (node (lf 14430134419) (lf 1008901980485582894) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 1130517866820010022) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 25840603766799) (lf 3252619) (lf 936856480001867844) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 14362001424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 12214337590) (lf 2056403) (lf 2056403)) (node (lf 9150688575524852891828) (lf 6124985639985762959368) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282159239) (lf 774711505823563816) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 9298113863140357341214) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 8265096218100487585864) (lf 7852597349) (lf 7852597349)) (node (lf 68727329366109) (lf 936825693676175372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 56628540203047) (lf 1144014371850010678) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 98967589650476) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 1130533257969762312) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408145) (lf 1098959680723943444) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 936839987327336486) (lf 11208417415)) (node (lf 11745452199) (lf 1135001672419213328) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 9371900848231422787630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974509) (lf 138004682096696) (lf 1974509) (lf 1974509))) (node (node (lf 44531361898505) (lf 3383707) (lf 1071984262045827142) (lf 44531361898505)) (node (lf 100617327796375) (lf 1135039055815114768) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 138550679928886) (lf 1826911) (lf 1826911)) (node (lf 113038991888536552793096246) (lf 9076536749378697986056) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1269907) (lf 1116985077504344104) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 8264952085320225423400) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 138552693194836) (lf 15906676901) (lf 15906676901)) (node (lf 17114783983) (lf 738668407972724750) (lf 17114783983) (lf 17114783983))) (node (node (lf 1384489) (lf 963880284506996808) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 7822320301741961707564) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 1130485979371716622) (lf 1941613) (lf 1941613)) (node (lf 3359007) (lf 8560027923010472411158) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 747680006213517334) (lf 155655)) (node (lf 57728185999399) (lf 14362001475) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 117659287601196) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 1130531059349127182) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 22541129293829) (lf 3490139) (lf 882796791127900198) (lf 22541129293829)) (node (lf 16040452239) (lf 900815587817930768) (lf 16040452239) (lf 16040452239)) (node (lf 7986667591) (lf 9298167915131978907694) (lf 7986667591) (lf 7986667591)) (node (lf 1974481) (lf 138001863196740) (lf 1974481) (lf 1974481))) (node (node (lf 1225023080250834952) (lf 3539327) (lf 8707908152260916215888) (lf 1225023080250834952)) (node (lf 135801968320663) (lf 7379454321087469649950) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 9298113876334496874550) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672231) (lf 8560036922513145774088) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 156136825651212) (lf 819749701120606252) (lf 156136825651212) (lf 156136825651212)) (node (lf 8523341879) (lf 8264961092519480180776) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 138552827412566) (lf 1892455) (lf 1892455)) (node (lf 17114833145) (lf 9002749776382260445198) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1597579) (lf 3408175) (lf 1107967979624644630) (lf 1597579)) (node (lf 11342749833) (lf 17046986878) (lf 11342749833) (lf 11342749833)) (node (lf 16040681615) (lf 9298167914032467279916) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574827) (lf 137998776074262) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1138699) (lf 3178857) (lf 9076897053841562697766) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 1116991671687872528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510272585) (lf 1008905279020466228) (lf 6510272585) (lf 6510272585)) (node (lf 68727597867061) (lf 138004682096710) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147925139) (lf 548880) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023593) (lf 8855247890182446678046) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305041) (lf 15033172032) (lf 15101305041) (lf 15101305041)) (node (lf 9150697582724241866934) (lf 936823494653034504) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 352291) (lf 13087653934) (lf 352291) (lf 352291)) (node (lf 565315) (lf 131952670539816) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9150593983432754987092) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 8560226076996030562318) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 882795691481956388) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1080987068958376032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948553) (lf 100067235512366) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485231) (lf 1130517866685792292) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3020005381) (lf 3309935) (lf 1107999865461932088) (lf 3020005381)) (node (lf 93089501971846011145191444) (lf 136347495432208) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765696389844770111562) (lf 138550545711156) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028021) (lf 1130537662727225452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256632915856606773254) (lf 10940039198) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564843) (lf 9150485867354883948574) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 1135030259721961536) (lf 1990887) (lf 1990887)) (node (lf 16712130793) (lf 675616914617319436) (lf 16712130793) (lf 16712130793))) (node (node (lf 99517413499013) (lf 1144013272338382900) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276696404162) (lf 6641611587432091074604) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835915977) (lf 1130494775062216712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490055) (lf 7231871355800711905300) (lf 3490055) (lf 3490055)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 8707800041680603316260) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 92363272028176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7852433429) (lf 8265042160611307880494) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107241) (lf 1130534359494672422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961448981879698046982) (lf 3424633) (lf 8560226106682844512324) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 17046683664) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 109963377180726) (lf 1810525) (lf 1810525)) (node (lf 69827109511271) (lf 9076464691784659927048) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 118209782145171) (lf 92369916002344) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 9371954882630858309662) (lf 499765) (lf 499765)) (node (lf 7315693605) (lf 9298122893429356281928) (lf 7315693605) (lf 7315693605)) (node (lf 16980549869) (lf 936825693676290060) (lf 16980549869) (lf 16980549869))) (node (node (lf 100617059377319) (lf 116561319460928) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416071) (lf 819749694476828716) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 1130493675819008012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277077) (lf 1044916484390305812) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 882787994900561942) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 15033983072) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362699776136) (lf 138550008840236) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507057873069) (lf 1130494775867523092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9740205138888510980100) (lf 3408225) (lf 1044926379994955814) (lf 9740205138888510980100)) (node (lf 11745468585) (lf 1008901980485435408) (lf 11745468585) (lf 11745468585)) (node (lf 65427317907479) (lf 9372026949020989390894) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577896691) (lf 1130531062973005892) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 136350381572163) (lf 9076861048134287851600) (lf 14161191059)) (node (lf 1107986125593821334) (lf 94568603549726) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114603743) (lf 8855446061760190873654) (lf 17114603743) (lf 17114603743)) (node (lf 136905775440055) (lf 882780298319167496) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1288081172555022350) (lf 11544059948) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819292335) (lf 1008898681950699560) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 138553498501216) (lf 7047274535) (lf 7047274535)) (node (lf 17114800353) (lf 9076545759876487626766) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 1089541) (lf 3391797) (lf 9076843001849941131286) (lf 1089541)) (node (lf 1044928033423917192) (lf 1008922877850550356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130855844003982) (lf 9298276000423524368428) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826572574767) (lf 1062934734277804054) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5033287691) (lf 3309929) (lf 1098986069003108408) (lf 5033287691)) (node (lf 12282388627) (lf 900819985864507408) (lf 12282388627) (lf 12282388627)) (node (lf 8120967253) (lf 7822320306140008218676) (lf 8120967253) (lf 8120967253)) (node (lf 68727329169461) (lf 1062963871671484496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408773) (lf 117658683621392) (lf 14295408773) (lf 14295408773)) (node (lf 499763) (lf 7379517371482252951582) (lf 499763) (lf 499763)) (node (lf 876645) (lf 17046683712) (lf 876645) (lf 876645)) (node (lf 8121147509) (lf 1098953083654291464) (lf 8121147509) (lf 8121147509))) (node (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7896161319033439420456) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 9372062998708729348180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227907) (lf 6124994653782087483412) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 1062939679261130788) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 1144037461594194016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 8855256906177794457646) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1130537657895387172) (lf 16040911023) (lf 16040911023))) (node (node (lf 94567463469188) (lf 3178869) (lf 1108013059601662008) (lf 94567463469188)) (node (lf 134702322573477) (lf 954873077803057168) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 9150539922645040398388) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 1130537662861443182) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84023517546408279781031942) (lf 963859941058854942) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466523) (lf 117658348077086) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 116561655005256) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 738667309400621068) (lf 1040507) (lf 1040507))) (node (node (lf 8412490009117514285188) (lf 963870386754863158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 8264925065921484406828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388489) (lf 1130511267736879112) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326217) (lf 9076545763175022510100) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 9003056033251550101540) (lf 4765048839)) (node (lf 34637770711055) (lf 1080956277062172688) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007206597) (lf 131953073193006) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194345) (lf 138001863180344) (lf 16175194345) (lf 16175194345))) (node (node (lf 96217938911367) (lf 3375485) (lf 9076861041537218084932) (lf 96217938911367)) (node (lf 65424633159703) (lf 1117009263874179088) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 9298059833138968330294) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260759) (lf 6125057697579801018376) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1024061) (lf 6715398561528040243240) (lf 1024061) (lf 1024061)) (node (lf 107598678076773038304034852) (lf 9298276015816687157320) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 69826975227999) (lf 9076734909961325903884) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 100617059360903) (lf 136350381572160) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528713) (lf 11543248940) (lf 4899528713) (lf 4899528713)) (node (lf 7315742795) (lf 1130517865075179532) (lf 7315742795) (lf 7315742795)) (node (lf 3326231) (lf 9076861015148939018260) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1062931982679736342) (lf 1335429)) (node (lf 10920940896786378440712) (lf 16107724912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044949476249731208) (lf 8855392013067104190508) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 1130531059751780372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9740205152083120300036) (lf 3539297) (lf 1107976775717666854) (lf 9740205152083120300036)) (node (lf 11678351528) (lf 1144009971319816208) (lf 11678351528) (lf 11678351528)) (node (lf 122060220809366) (lf 7379517383576880857140) (lf 122060220809366) (lf 122060220809366)) (node (lf 16577880243) (lf 1130537660042870852) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 98966985670672) (lf 9076897092324469669996) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 95668115193886) (lf 31339772813353) (lf 31339772813353)) (node (lf 2089183) (lf 13422362688) (lf 2089183) (lf 2089183)) (node (lf 135805995245751) (lf 1071931485487300616) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546511) (lf 1116987276527599660) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 8265042157312772997160) (lf 17114325167) (lf 17114325167)) (node (lf 7986798663) (lf 139654083887216) (lf 7986798663) (lf 7986798663)) (node (lf 16980517089) (lf 1107963581578018830) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 7231871364596804927524) (lf 4630585349)) (node (lf 7181033515) (lf 1135023665269669972) (lf 7181033515) (lf 7181033515)) (node (lf 1712209) (lf 7379508373079091216430) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995246) (lf 1130538756467507222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13624270987) (lf 3244397) (lf 129749620408376) (lf 13624270987)) (node (lf 1482805) (lf 1008906378532012048) (lf 1482805) (lf 1482805)) (node (lf 1549291054145634376) (lf 9150485879449511854132) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 112434676557187076642734132) (lf 1130538760359821392) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237015) (lf 131952334995472) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 9297978755151535980574) (lf 417835) (lf 417835)) (node (lf 843811) (lf 1117009263874179136) (lf 843811) (lf 843811)) (node (lf 8121147449) (lf 9076734907762302648328) (lf 8121147449) (lf 8121147449))) (node (node (lf 88253503491431971867082756) (lf 12080930868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910847266882) (lf 9298113868637915480104) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807751488355205487820840) (lf 9372026976508780085344) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3318163) (lf 738671706507608084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 882795691616272420) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 1144050655733727352) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309199059) (lf 11677466670) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1130511269750145062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3309941) (lf 1099009158747635768) (lf 1171471)) (node (lf 1098981675319574692) (lf 1135017065582231568) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 9371954894725486215220) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 7674476113383164837896) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546503) (lf 1134996726899245086) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 138549069316126) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 136352864600136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056435) (lf 9076545758776975998988) (lf 2056435) (lf 2056435))) (node (node (lf 30239724216359) (lf 1116992774085738550) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 9371729710346070769708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474212521) (lf 1044920334828765192) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162383) (lf 1044916484390191124) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 9076897052742051069988) (lf 11208302727)) (node (lf 11142328842320922066958) (lf 954857684640038928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 990909030104334484) (lf 8265096203806836424750) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175177961) (lf 138004279394360) (lf 16175177961) (lf 16175177961))) (node (node (lf 783713206178758790) (lf 3506557) (lf 1071971067906097222) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 1117015860944044048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980386013) (lf 123157516910646) (lf 16980386013) (lf 16980386013)) (node (lf 65427854778423) (lf 7674584199774221926408) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1220745) (lf 1008898681950724136) (lf 1220745) (lf 1220745)) (node (lf 138551150149804) (lf 7379508369780556333096) (lf 138551150149804) (lf 138551150149804)) (node (lf 15638241445) (lf 123159530176596) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 6051207674188580175886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486285992611741450374) (lf 13423108168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 1116987273641459756) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 1130537656284774412) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 7231862349700968775702) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 1044917583901933590) (lf 1335431)) (node (lf 128104447402149) (lf 16912769148) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 8855401020266358947884) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399415980) (lf 1130537656821645332) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13490004101) (lf 3260771) (lf 9003056034351061729318) (lf 13490004101)) (node (lf 16107552936) (lf 12080021520) (lf 16107552936) (lf 16107552936)) (node (lf 1108007568553951382) (lf 9150404814656219037748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867123) (lf 127553751547974) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3556941829) (lf 109962102112272) (lf 3556941829) (lf 3556941829)) (node (lf 66524279136297) (lf 6715425577628246376478) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457348688) (lf 1080973869248479296) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 135805189939383) (lf 7674728314962298044424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1835166) (lf 819750800632234030) (lf 1835166) (lf 1835166)) (node (lf 1441187619047702584) (lf 9371846801737359360040) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 8855401042256591503444) (lf 16577798375) (lf 16577798375)) (node (lf 139654890193120) (lf 1062927584633339918) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 8707610890496253411364) (lf 2483200005)) (node (lf 15772000427) (lf 1135024764781297750) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192721) (lf 8855247898978539700270) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114734831) (lf 90170355925028) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140957195) (lf 3162479) (lf 1044949469739221048) (lf 1140957195)) (node (lf 31339638464533) (lf 1144014369366392848) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 117659824472116) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 1130537662458789992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327047) (lf 774708756708950046) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548459) (lf 1144001175226941470) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 1080981565829988416) (lf 1990885) (lf 1990885)) (node (lf 8121032761) (lf 9076897037348888281096) (lf 8121032761) (lf 8121032761))) (node (node (lf 88255274414894044026257412) (lf 1008913530995081268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 9371954888128416448552) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205353373736) (lf 1130484879457419272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3482023) (lf 8560027921910960783380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1062939679261245476) (lf 1543577607)) (node (lf 11611185293) (lf 900806791724777488) (lf 11611185293) (lf 11611185293)) (node (lf 8929188018558074372242) (lf 1116988373153087534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171752) (lf 1044926383417786406) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 25840603750411) (lf 3277175) (lf 1044942872669372484) (lf 25840603750411)) (node (lf 1098981675319459988) (lf 15033171984) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728667) (lf 954863182198341686) (lf 1728667) (lf 1728667)) (node (lf 9298262528114529304756) (lf 666607515399782408) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642887) (lf 783718705078321192) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 8855401012569777553438) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 9150539933640156676168) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347516) (lf 1044912086343680012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 56628003266567) (lf 524323) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120453701) (lf 7822230229749414133804) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835670185) (lf 1130534357481406472) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457297) (lf 1107966880112902164) (lf 3457297) (lf 3457297)))) (node (node (node (lf 747680011046158471) (lf 3293529) (lf 1044926379994841126) (lf 747680011046158471)) (node (lf 12819226791) (lf 1144008871808172048) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653250196) (lf 8855401021365870575662) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175177937) (lf 138005084799032) (lf 16175177937) (lf 16175177937))) (node (node (lf 44531361882121) (lf 3408255) (lf 1099005860212703302) (lf 44531361882121)) (node (lf 135801968418983) (lf 1144046255204073488) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338135) (lf 139650191573046) (lf 6510338135) (lf 6510338135)) (node (lf 113039213253971785714155574) (lf 747672308692598792) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1269899) (lf 1116999921246863400) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 9150395800859894513704) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 139652204838996) (lf 16443547845) (lf 16443547845)) (node (lf 17114783967) (lf 7231862345302922264590) (lf 17114783967) (lf 17114783967))) (node (node (lf 31338833174565) (lf 14227767363) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436416009) (lf 8855337969871575646252) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930667) (lf 1130494775464869902) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408159) (lf 8707601875600417259542) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p33479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f412c81ce9f3f018c02e805b21263e7404180850012000410d8f810ac216ec45487ad100e06ec124824d053a19fc7cf480d80c601747028e03010602140b88f7510fa3e7434282a122ba09747c0880d057e409c7cc487d81060214031805d234a46ec7cc8f81237a160c43e5093835a168411181f6a123086c12e8296a04f10145bb4fe1816a0a2407b4f8d8ae6178a72cc00b0002468a5d9c2a9061522661b183a090fb09740e74839a36220e23d9c7b310fa12e241dc249053920362b6800b0002119415f83bd231e0ca23c2c7550f0918d6462883a88470b8407f8083010a017c030806300ba016c0048001084640747bc9007050206b40fd81f30a7615142c385a70b42086c813901f1ff240442b087350b7622a43d688070376092412690e12041108e17080ff01060214030806300ba016c2118f9b211a0a040d681fb03e616942d0821b02e243dc879905b216646ec7f24423901a0b84030806300ba016c31a90871cb23e3472d83af032e226407b8421084605c400980231f9205bc5d98685080a15d48d38fe097671204030806320f601747c684230842396c72c80830102423c39f8bb309ca124c22a83cf0afe160c84a874b045e119c5da43cf875e0f3a5d9c06100c641ec847873f00ba3e342129093075e020c04091b922f60f241e79091088e15fc2c18657212a08bc2338bb2a3730214030806308c211bc46b82c32129226603080630c6a01747c681971cb63964170805b0842108c44c816f02261394293819e91330184031805d0c6a3e34406908701da108c210828721260ebc72d8e590106021402d817102aa3f2483d91c120720afc44c908f0d0a10142ba91a7237147061d781ab00ae00b27f0c3cd08aa139231ac80d05c2020c042806300ba016c0048001035a18d40fd81f30a7615142c385a70b423f847d28f9d04363e047c985610e6a16ec45487ad100e06ec124824d1f3e438633f861c9fc306b402d81fb0b4216942d381f3032e03dc21181710026008c0b7849508aa470487090df1fc242a410d91bb20ad47062a4853b079d18d6031805d04d20a0414186351f4146f6041808500c6017402b80551f0246ec7ba4635835a0b84041808500c6017402d81711eea3e4c8df81f90a7615142d385a11f4a3e7439b86351f3e19fc30e8261237946fe041808500c60174111821b1f3a46f67c091bb857e22628dcc4e508aa0f1a44cc0090002162439f8561113146de23084b8a34315d41e3519f8af60f1a8bdc57b079d235e003800122f51f9647687e4917f1edc46b48998b7606f43d4d1b111511bc62c18057079518d62c8800b0012156c32b85ed0b76229c3d48899117e14e43788634a2ef222c42e480da33e0b848bb80ff01060214030806300b6423485981ad03f616942d090f7101a43ca8bbd19f05c2020c042805f00c2018c02d91a1200e06b40fd85a70b4a16848139023203e45dc80851a182e246b48d051b58a56067a8bdc12522f612e28d9c87b236323b440351778e6a45da8d0c083010a0184031805d00b63e347ba8f93035a07ec23285a50b423e848d08f9ca357147425d519f85c2017c030806300ba46ac8cf480d8e7e45da3ddc7bb101946ae07f806100c605c48d891ab211946c60b8806100c601748d591af9f1a46b62958197033d46ae041808500c6017402d81ad05060a047d08f751f2611948d08f9d0b4246a611181f8a34f149c22640bb82fe02ea8d2c465234109f613f827d06b1468600580010abe162439f91a0a347157c8d0c5bb22ea0ef28bec4b922fa0ef28cfcf790502401a8cec8ad2337231443e51998586333a349c2cf0b021a4c36f51978eaa07ec2d285a70f0946562d381f8a32706b40fd5191825204bc0165183a306147a8c7c85711da20e23eac8dd0fa945de2c49176a31b46343c587911b2946366c5918b8f12363a3f3c8c50fcd22de46e88b6a3131a3c36b517ba2f61f928c3c8ed10ad46163f9888e904323cc410518391e2223a8c0c85d1116202a8bfc4b922fb215c8bdc8ed10f545e641888e90fe945de00580010abe0eec2dd917590ae23b445451318a7244c445951738d4e0da43b048c99192198247ac83111d223d28b8c59f0bc117ae29d87228bd317a429d85ea91f7449447b48cb8b461c8a464c8fb11fa23223dfc7bf1195457e1b5915ea2df44cc477516d91e2459e1b39166a2d70c4c1a6828ca2d306bc0d88358a2a31d348a851678e9a13cc3538760a2a70dec8a9516590921fce47987f28fc3455c1ce47c18f821f8240cc7a9103208e2417c8f3105d458e1d883b309c92486490891f0059458608c869d08f1457e27986070ec54576154915b84760dc41ac515989e606128abc8f1109145560e0829ea2a70a9417a515189e61d828a7c57f07994536402914b91d6203a8a4d12d0745451e4838851873a1f0e3e18850a28b1ea444c8538a287240c414c8cd1051209647e8824a2830434016513f88aa11e289ec1c3045d23c647988f0a2770dfc1d09139832644de42387fd91fa1ff289ac90510072254401513391fa23ea898c8eb113144be1d0912d91f623f4423512b86fa44a61b083a1018a449e4278187224b1f043fc5123818a061c08191218fe623cc3ee43a5981a031457143a3874a0cb41d1511f89da0d840c2511d86fe064288dc5fb06a6139288cc41b0855) (ReplayFast.packedGroup 6 0x1bee37f85350df53916722874920d61a2437e86fb0b223de2939c037248549a69349064a4e306942cd81e2a397069417291cb012949be1d481a50b36078c1ec82e109021c9a936c86924aa0782934d05b24d240ec031809524d71f3c422886b23b549a682d8063012a49763e7884510d646a692b906d0b4206b41ea8ffb060e46a292bc3a90b2e121c1ec43d5875212241ea522f8506424a8fdc05b24ba3bdc03a807700e6416c7fd903b23f63e0c1f69257034a0ea424483d910d2222c40988af03c216ec2dc82710e5a1954917525da4ba499e108904aa4bb100c92e48b191622052910c80f244148be9179068a4cb163c172873f244246fc928525da4ba416c2c6805b24c74904049526191d6497e3e48092a4bb416c0198fbd0b1a0ea402d904b0e7e483445388eb10c20f6424481711ff5496e131825b06b149668c38862a4af081c82552559116204a917c1a503c648bc0f082e120da09a42d1877d23da153432952538022006c2ad906704ca033a928c55b0b75493e92485baa49b16ec925d1d92493463c4535247806605c47de52458a9a1b5a921c3a70ad2118c1de52418f9e211443591d8a47f0ea41ea449d8752219c1ea449b8936134c24e523d88aa126291dc68f0afe155a91cc1771f7948de23283bca46b489c914d2290295453e1d7914ea467017c0a58005012548c601b8092a45f0bbc91048b1908a22c42db522d806a00c47a8522b87520f640a4922985be219a913c59709220f62912d20d00c61f3645780930623222c3e6430f861e0d141885223808a47ca813c1a3204d48860d29218a43f0694173820703c646fc2de521d91ba1f6290dc1a5040a07848e4d1c9012548662c7806b03c5485e0d2810905ca078c0a5921590220b7e46287ec85b70b7c19e82daa42744d40c84bd98a221252370c15b0a2a126236dc5390df2226c47688da8c47188c656836d17b1188e1b1835d06be2f8a30fc6e10a7e1b6a29ec6230a7a187a411c8cd1045484635386ab1a71483e219842b016e03da906c58d0b75482e2c181d288db11b427252098d1e1b62902c68f0afe1b62900c38f061147e68fc92012409481e29d853d0ca548168fc90bea40715ec31152018e7a442a8ffd0bf2186195c86051fd908a22c28fdc58d0b1e42320ddc1a3007609340dd51f98e7e1ce486251f78d1e47b28fac0b101ed47ce05880ce8e531d543a9879e8e4b1c942a38728a3e306b40fdc5a703f547be480883591d220d28f6c5a30efa1c8a8f5c7230e420c1c24b51e9816203328f3c17f0199479622b869aa3c7218c468c8ed11a147860d7823d005946f603191bca3bf0b9c0f151dd803e155a8edc59b23b30ea41eb51d78e721cfc86d51d5850e0a7a8e9c3a900de0f628e8c80911ab231446a51cf85520d628e6c1ad0b4a155a8e5c1e32393452c3e451c78a1a10b28e2d1c515521a9455051c58d4e1aac5784807900e470e47687caa37f452c4534875a31e21d28dec3a907ae02448ddc86111d61f228dcc40107d2374a8d7ce7f057e387a8d6c0550799469e2ce85e291cf0df41ce47bd8f7a239a3afc3630ebd46961d383baa3470ea41e9518f91d621828bec2e7170545ee0d181ba8ebf1d343af46918eae1a42848c3a70abe0fd41dd46918d221392813c2bf0ac200fc0de50238abe0fdc2dd4837834a01ac17281e1101f0ca440788eb106d3f960ad851503350346068801301a922661be88989fc31b3c35e85569f4b1d3c37487729f470d8c27584ff1f43147c7cfc3a1112622544274f9d8ea613e4362876a9f33119c0c24f9380aa0f223d6c7cb0f57003c3d687aa9ef3147c3bc8f75a2662232005c00b000245f2701c3970f091fa62bb821f0bc909f62b081ba801303fc02f806300ba09f480e8f7900121094811400984fa017c031805b00c2401c02e8f790502424c80f80090e7e4042004c27d00be018c02d8061200e01747bc82812126407c2c480ff203a0024042c687053d002613e805f00c6016c030900700ba3de41409093203e03fc80e8083010a0024000821b1ff215842dd88a90f5a201c0dd8249049a0a7433f90208f6f1edc3f4487d8e3a1e8a13ec0ff01060214030806300ba016c004800104fa3e6c8468197050206b47f080f72126008c20e90f310fa43dc2d281fb03ee0c1c10d90b321f6416c2c587350ac216ec45487ad100e06f415f81711fc921f602d909321e63a7474d8625085614440b7817106060bf47f290b306b246ec848905a84fb0184031805d04fa46ba406c46b08de1392211c51d033d09f6031805d00b606b48d6827d1f420a0c2d2909303f607dc7ce83071f263e942c587351f3d09f6031805d235a21f41838f931f4a09f439687350e623e747d186850b42088c7c6427da35a018c02e887d060e3e942c88f9305fa0c0c0d6842300b609f48498f9f1f3a07dc29d8f9884fb01740318f9305fa0c0c7028e03035a079c406827c90fb46b481391ad035a016c43e81fb03e6161c7cf487d80c601748d684231f26017403181711eea06b402d887d1f3a46fc870c5a103f121f62d5806300ba381470181ad0106021402d81711eea46fc43e91bb03f22e2c13e8f810a8e169c3a58111059e0ad2813c1ad00c6017402d81711eea3e4c39b91bf232a3e927ccc06300ba38147018083010a05c47ba91a510fa46ec7cc83591f02)) (q (ReplayFast.packedGroup 6 0x1df4390525381f202420fdc07d035a0c1c0fd51fb8006494c8fd52778af249da950c7cf108a21ac001929f8b1a476294ec55d0e72483294dc03301254a66076802ca48f491c049524b8b1a492a94bc5f909c947f63e791fd0b714a1e8fe87cea5071944701527d8dfe024a834c22d0d061792832c06b242d3e0e11683da91c701541e54731840a01842cc873111c53de62808f788007000c82543db8cde1792001d05b24fa4a0c77b80772076166c0d280731f0601d47fd805b0752419417280030b3a167c834906d04e212441ed4003a4fa4a0c77b8077207601d47fd82e520b6166c0d280731f06016c1d4800307ba41941f0848920b215d411685e50cde41a413883daa507416c1f78002a4ff0b0c398925c916b23b445a527da0b6000c1ee906507de0f8477b9059009608b405243db87b60792219c3af0aea012c1e5442f885e135421952698ad211a435a525d840a0b9c4078096a4b703943ebc8eb0fad230e46e88c287b72054422886b07b520f647e883d06711f662ea85568007000c3ec9064a473042491ac465008204928e5c37105b946b63478720a35746b494547d9a0b61f6403b903b0b36412c03a8ffb05ca0ea402d927e88ff122423f50e18d12021a3eccef720b6016c3ec807d207605c482582051f7a3d46019928c8fb33bdc825905b00b63fec3ec848908fe3d4481d447f875211fa7a8cef70022006c03d8f8301f203347a8485789220ba491a47d9a0b61f647fd8ef72096016c00f848910ae1cb491f886110ce23ac46287c910f21fb404784bb000a14740a490678316067a42bd05b1dee215c81d85a124ba195487084890b420ea4934866f20ce41a42c985ed24fa0f64170886903ea222c1349296a3530dcc16a447f840a11fa0a6c0dd029943862ba857320b24a0c8354857840a166c8e547d99ff6412c1d4805b03fa1224111903b08ff166c92d83d785ca49c2112c3a710ad000e0018ef720ca05d482d822508124164051904b1ff601b4244847f07ae1cb494c43d7a096416c11280a31ff611fc244806d081241641d483d7247111fe17082e508fd0f5e94983d70ab215948d59066844b1f64825806d044a029400b804b008e41647de90e10e5a4a1c81d84890b4207e41709292a1c3089405280471f7a012c82c801700da0ea424490e120760b948d49292a1c316840fc85e705c215641eb422580da0892471c0970d121bf4471881491c31c44187447fa07606b4870447b88f6132c23f485788ca010425c887b10fe23b4445885711c20ef429886fc810701bc0415299a4724a4e0848465029612e43f7c7ef108a2202943d04b05ca166c03683a924ff12241ec8867118a1fb40a58109247149ae388849aa4c30ebc1e6525ba4aa0f628d6c0e5243a21928d5c73720da19dc72251a98e7a1cdc835906d1c8f1a0c2b98e458b3e178a3b8c4db09aa1252112c3a903fa089481d81a50b360b943b881e29c87215c476806f24fd1fae8fa8f828fb305d47fd4771902a2114435876f89120f621ebc04108ca04241de814b10aa0bfe47587ea8007419400183d684ff0b940f140e789b6125206ac3af00a20f2a043c869250e1bf2041d25724aa025a001c0032096081481d80d524c23d440fe8083010e416c2d081ad03f20b849179069212609fc39691a910c621a443088ed111623ac42b88e110f2039c8368487097212ec37d84e90ede1dc472240e78e5a391c721874505fe0c1c835925b1ff6490c150848920b217642e684b9075e46b2001d04b0006416a04bc1a5012d000e06a874720da000c935903a800703543a3906d00c61cb4849849d04d246a47c1886110ca23ac46e87c910f21f6403180930006039c0c584872356067a935c06105ce49ac93852818bda1822935c815108a21ac94940d581aa49ac94052858212052a935c0d5010648bc83485a1035a07f40fb82690102416c94291a90b2649ac8335297918e18da06ac0d520b5498607c8f83093b0a0484940d5893a4984017922d04ca0352949c06323b51276031849d20da419c949903b252a3fec923906700c64a4c946903aa52b0ea4177922724e2495692a8868a4c31274836806324c2495a949c49d20da165c03180810b42424c111922f04d246a4834926b90d217b444588c70c6e195492ec5e30bd215d4207449da0b6497481d806124d6412c030849ca5231444272449d8126001424e92471ff5127603082e50912052c3f688c509394a3e030928da3b649869308860a4bb416c0d6859f00c6088c0fc82e1060e3fec92e8093000a12240a587ed118a219c8d4525d80c64972945c59323b14a263808556a4f3018c92b5269844649e21ebd06507ae49a2941c05f2505238e42288e2913723b444d8538a50f222c47052858ae207f493c48bf835a07e2358c03708c6490c358885d917e2172941c03724861bfc0475281a076081482543d787ae412a93ec0630752122493e83d8a4ff218c8ed527d90c2219c47588c50f921fb4047800502950f5e82d8063075207f4102903b035a16840fb922f050209a48348f830b260f5c430886511d623743e487d901ca000c04751ad88c246b28efc1a500c2025e2cc91de812b02540008096a4f70e9c01b83bca4f319dc2f15245a48a186293bc68f0ece1b5a8d6c46308ce41648d68fbca4eb1fcc3ff51c384860d6237fd1c310ad) (ReplayFast.packedGroup 6 0x465a963c4f508ed4b1696085bca58704ec3d543cd8d1e1d0c1e652c1914e4afe8c791da84cb0f7439f88a50b7a4944800865504ca3ffa82fc06703c647ec82f855d1026452c43488a723b616f4830865504cb1d9c132505f80ce078c8fd855b1026417c43491daa57b496484852bb8abe1cfc0f1412b8256045a95cc55d0e7616ea848c03d21214ade2b483bca56b14641c8819aa5074a0c07252b38b1e166c82e52b185ca4a12957c5750ae63fdc80092ad8082490a801c48720054aae2449064a553219c16f9284a54f0b9492a40b381660332951c2ab022d4a8633585e0a35b167c3a291aca50748743d7519782ee000c941919702ea454c916847702ee4a8495184891aa14a8e82b929d1f754a867fb8fad253b11946a75295844201dc90d528b8912122c8315283809605dc8a9922d0b7f0f2c1e4857f08f116f62df852d0b7941ae03b906aa4ff11cc8a74b2f960e2cbc18f8b46a0e341c482a873320993e0e39a8f82a4f305dc23c52778aea0f2a938c51b033538fe71f8e4109c949be16f800ea2d70e3c8b5526d9fea0bbc82a5267908e0e7a932d25d0abe01044549187077949762af85b8a4ab476c927d2552431491e91291daa47715ec1e550718e6e1cfc838522d89a6136c216522b883a00b2913c2e10e554896435921f902a078290dc28323d716940fb519787e60f9c82b51538992454a8b9c7e7001d457e39f8ffaa2a71334216512380de49ba7ccc4ed1f31238e1d788e2a237169c8f5503b8b46491a7d2c06d24551ac61fc86b09f07163c90f48fd80c2486a479c3f1244923b61b5912287770e9c1dd48eb8b1e48b2474c59324d9237e030925c88ff01bc23f48dd840e4992466c1ad232d23163ac911a914b0fb494e48a38b3a3e0a398c2e70e612286030927e913f0ebc91d489d80de4a5244ac3a9244d0f5e03783d684fb068c13e48938a0a3e923b2c74d0ec906e60d181b8837f068c0df41b7834606da0dec1a303790ede1d383b687730e9c1dc488b862a454a0f2c1a503c90f661d483d883c306940f047758e9e1dd23bdc74f0ef51dde3a787768ee71d3c3b948898e9a457a443c74d22e51d863a687608ec71d343b147798e9e1de2442c3f72075214e3a192768ff7214c3fd4843912a210a3d8c8950f61211644a88928f8b21143e247b9908a1ee23e7c8450f9d20ae445882a8f6b222c3da487f911621fa434c88b10d1205e46688168fbf23343ef483191d220c2420c8f310812076479881c90db23f4436407191fa01c2419c8fd1065206e462881a9107231446f483f91ba20fa3e3c8dd0f8d21de46e88768fa723b43e9482d91d620b23d3c8eb0f4d15be452856e8a73228c29c4873914214e2438c89f0a7121be44e8538898f2224263486d9106131a421c887098d210644284c6883321cc20c483f90de1062416c86d083120ae43884188673210c19c481f90820ce240ec83f06710a9e41682a6903720ac1534239903a08e23e3c81b04711f1640f823880e31f1403847b18f8e01c2007c7b1001d1ebe3d7800e8f4f1e9c00747b58f6a003a3dcc7b9001d48de034928aa43301bc938520b87de49e28f2c1ab2415159e3ab91e48377159c0dd51db80de476a7f2c17b1fc9409e10690269f270ebc7c9519f875e467a8d0c3af23411fa62d087e8822f05f408b469b8eae1a6a123c1af048d07de0d681f683eb06b40fa41d38356074a0e8c1ab03a107360d581cc839f06ac0e741f3835a07ca1e4c3af079117ee3ac85fa856b06c415a445f8766117a0e5c1ab0395066e0bd819a8ed71d4c3b5515186de45421e5c3af07950f1e1d783c6a32b01f48ca52178a2e4a0a24ec07b09391bc61d786f0a42b01a40378f7aa37f0d341a3830a87a716341d4924f07a5457622a8494a0b705440164ffb87ee48da3e6c7a30d8a1e82001c7cd02ea000a0f1c58f034a46fc0f140039ff6000c036905aa0db01dc0d68221050207da835c2210149416632b85b4a09701ac0d29285242a48623f5c3f70fd540ee02087ea9f7b17dc30c48618096103242bc38f22b91fe63fc8339112a210a40ac845102909fe103827e80071f340bb8002877700f41dd47ed8cfa099a1e6c5a3254507e62fb911880073ef4001905b0b1a412c0fc903b040e499c90b41f9a0b6000c825873f07da3ef42c683a90f9a06b403b92671ff60424244885707b241b443088670b4e23ac46288790fda12e4942846108ce1194170906b20b207e42bf83af0096028c1e6526782ea1f3290bcffb0912485a923c3af0d1e48ec323872aa46f010481191750fd548b61038735012e46fe8df85baa32b06b4183919490af0ea442b52038f56218a77bc4db093d1f360018ef724ce1f323f7c7ef02951f3677b800308061f323f5c3a70abe48da3e6d04b1dee000c39f87eb090216ac82d84150752163403183d90f9a21a44309059111623ac45787c90b76024c2ac80d5245931968b2839a8edf0ea43b747cd806e1f34811426584ca480a238c10f09c911b6238846c8fd73bdc825905b00c61fac7fd92a1248d1fae77b905b00c6000c2d5841508fe122481d87eb18ca0a0495343bd874e0ef28fdc1a503c509fe0d2858f04fd1fae13480030b1a0ea477b806307b2218447587c9012a024c002922d245647ec0c580dd0fd54a9e141842ea54b0dcc1ac526d834a4a2c138926ca547))) (q (q (ReplayFast.packedGroup 6 0x428483682810a7607cc0e781d122060aa412e825906b20c0c818829f00da111c8ec92bd221d3e164b983dd093a4284881859b1f0a413e0bb8fee9f0b0ee48a9885492e700ec0fe8073014a012483990d504ff08340ff9111093a428201dc973045a444401d90ef04fe0f8c881427f80763e14877403b92e608b488890510442428401d83dd22064b04827403b809625cc1139073045a44441f48f710076158486a82212142464c7f7927f02e6445c81882c100d606f48a6827ea32725cc86a822d2222089c8399051204e46c4454904f20e30fb4881505f8fce20224b9c07302ee3fbc4b991111f0243bc020905f009241cc2b690d5057e06f440487e7247241c282fc073014a0f747c24f81809610240524973a1aa05d482881771fde1cfc7fd90ef00e6012c052910307520f741f48f71007240c424d81090ede01b4244905f10c6219c4b990a10f560b7c14080a71f013e167c29111093a4284881905f8b3605d40bb90d520624aac7f750518b0e163c83690a09f0b440c2c6905e87d3414488783e923263e141108227214241cc1fe85610b1e16e44539047a57e440a7c2d19320a2443c1f480b1008a01cc05283dd236e41cc2b0904721de0ebc881858d0b72229c8c792bf0ede428481881ad05023e140f95047a36e41cc0398045014a0f748c99051221e0fa482391972142161c83651b7808a033e05880cea32702c40229192a0a302c402290512327464c83980cf84be033a8c9c20d21a941460398045232641440525197808615842dc88a9236245ec1249222a327109488a858907ba101c88190ef20bf417c8a9d18f0ede41c60ba9030a0bf157c453920d0e7e4352828c2212142089c83990d522060fb495f92a7100a40c481381731fdd0fa632d9115252a42841f4820721a90fa632d9115252a428488183e923b621a4457858f0caa4754827c22721aa41cc39f85610b75411e2c7904f208e4972827c8a9114e461c8a588851fde05cc86a83a72061411e32a865b23aa4452801c58f041207827fbc06104124a6a57acaf515ee3e962508aee9f130a2c2d291929f0f0a2c8f54f85805a058c07b4f8183e603dc170818b029d3dfe1c8830c9ef740ec8d1476f80da1dba112c73704493dde34492430dfa220c42d4147828e3dce03b8221243610ba723c2a905a9367e2d381f695d30ac42b3492f8486155a461c4d309b610c243ac58d0abe49323f2c5450c3118e628c819a879b45d42da42658d9a11d20a6c5710bc5051e9648147029a3df4396873f0e7a1cdc7c28f871c8e3e220a6c147232e0f741328409029a40e481b806902ea3fcc244923f10c6219c3f282df02ee40d47da923906324a120a6c265028e4b24033919707ba0f348ed886310ce461c16f919b232e10241ee817502ee3fdc0a686830e5a000c4618639096e118c2328fb71f821cdc2b98e451f8518e6257843f0c72367a0a6c00310ea0532461c48920063eb42cf92af0bc521d625484af15d218e68a9922d08ed0f361e690488883166c1d48067034a042402087ab01b23e921e6c72d0e7a1cdc8308e4720c509960a3919700060f740ba817704ca18e48ed886510ce230c16f806720e20f347fe892f20990f362cd80670e5a1cfc39c8ff51f6e414c2448109079a052c82882e104e21102132c265207918e682e873f20911106392865b0eda18e2132c73f2069051e8cb83dd04ca10240a38f7b1f023dfc90a859b02ea3ddc24483d910ce466c0bb84b908ca3dca0a6d1db10ea11020a3d19704ca10241ee8147207240dc03481751fe6122491f8867233605dc25c84651f69051e8cb826507ba051c0a690469e9f19bc8d3414d82ea05dc8ed886b102a219c8cd82df10c6461c2cd8067209e3d3c7db8fad05ca12240a6504fa09e122457a84b908c611943a48fc0a09f0ee47d65047a32e0f748ed886705be019c2048ff782ea05dc8238ff71f723fe624492849e9f218c8c383b9808211941dc425b8ae6167c3a285e2828f465c132840920ae4b241ee8f4f02ea3fe4033817720923eec172804108ca04249498147251612f428e86830e8e1e8c150829f072e1df412d828c9e9f465c132840920ae0f747a78067034a05d40bb8ff925963eea81fc39306b109968cb83dd04ca3dec7c28f81256648540ba8f7709120f64435881504fe3df281dd19b10cd3d1692b8487259d09968cb840d00960f740018265207a40e4034858d23b2219c8c7919b114e214c81f857b02ea3fcc24491b7079d2a363f9911e84cb465c1ee8265209a2a3482e414d829a0792546d1db10ce0b7c033817502ee3ff4497cfbf09124ac2429c55b0cba16d2132d197081a05dc0ba806725660f74001892f01f609948248fb71fea476c2448867231e0b7c8cd88a7250a12e425d82ef08c2119c21f905520a616d4429855b209d09961ee8207151a229c13292a705ca417c7a742659ff209947a24a8d80ce452c8c7827f23b63fe2497d2c9232e10340bb817500ce0f74535820720923edc9668ff523b61224433892f05be466c217928509720b840eb8467151a40ec82952cf90ce466c25d43a780d609fa0a3c3a700ce069443d8879230e1eac17f914b077a051c29680df03c94b2e02080a925954b367fa9055061e0bbc2458ab4a5970e9c08484650f4e21541dc504b85de122c82550479fee0b9482352c98146) (ReplayFast.packedGroup 6 0x46c41e8a9b108e0e820dbc2bf036d411e7f792ed0cc2156401d8f3b21aa038c850820500663eac82883dd20e244442ce92d50bca1f2c3e482292362452c83992ef057e09a496646619fde00ec79d90d501c6428410280331f56017496b91110cc2100c049466181c6428496b91110b1e411c8878fef25da00ec79d90d5040a3eac02e90510c4a3b2c3e587c9062246c48a588af204e400c8fd907304d209ac13782e3053a097c7b88181103e1efc88183f10cc216e296bd047221e3fbc976803b1e76435407190a1040a00cc7d592d50f961f248d8914b25ca09a497752d580763cec02e92d7012603e496a8f70a5df038c850803b1e7608147d5805d03c2166c88152ed8cea4142823c03b1e760ffc86a80e3214200ec79d82051fde00cc7d5805d01fa023482387c8a5d7476c88152e5853e0a74114824922f641ca971c461222b160c88a52cb8cda443a961c80703794a8601d8f3b00ba0f7497152538b06015c07247d780a6160416981d0812b00ec04a8f3a8a6f160c02b83ce87ab091c1ac40e3a0a23eac01d8f3b07aa038c33792ca81c7414414185a503fa07dc03e801100763cec9659103075240c40fe803b1e76017494890d5041641cc9508f71006202a407c808f0f961f248c787d723b248fc071853725850f5682885a51f56494c888922f044619bc03e910320624a4497287c9231e440c01d8f3b1f5601741ea529180763cec1ee83e525221792929cfab00763cec92992e507e2440a972c03b1e7601748498f7125ca4ba6839803501254b9601d8f3b0436097c02781cf0b0648c4877525380763cec7d5805d22061f248c7803b1e760fc494f429b85020a6a849c03100ba494a828d2df20a2424a96fc03b1e76496e0319102a1274b7c92d8f71212600ec79d92e525cf002404a52e5a5be00ec79d925b1ee200c48498092a22b015c93050518f92463c96f911520a244442c492e3a3b2440a8fec0310b1203fc32d91fd012145d68ba91a4a5bf00ec79d90510806444292dd051222200ec79d840324b5417e82f81bc819f013c067427184e2400a92dd10325be0144027804d21de41cc7f7911520a2444401d8f3b00c6162492d90512222157c849880b249a435296fc03b1e76018c88a909325be3eac91b886b10d21f3c457809320a24444849803b1e7600d401b803320e643bc7f78583079e11cc4529116a5bf00ec79d92df006a033c83952dfa0a2444401d8f3b00c644542c492dea5c315b48a952dfa126498a96ec575080a035296dc05524fd4b4e16092d2a5b315cc3a485e0a5af00ec0468f3aa5a715ac0de52d187ca476295ec56d2349414695e803b1e7641447b8803125a6424c88a91030b26498a967c685080a1792964c13105b14a4e154830ca0a300ec79d92d120a200bc01a929320e54146969909300763cec96490a120a21f249675051a22a1654969918f220641448ec52c9a5a6424c88a803b1e7612747d592d52592024a96ad051220520e641c8328a5a700ec79d806100ba428424e8faaa0bf417c09252d18446428401d8f3b00c208a483980352126440c828928ca57f4afc3e452cf81260f741fc90ef00a249da828c03b1e7641441f2805121dd4b3641d81b6a5931f248c7923722054abe13488fca55700ec1ff8f3aa52315d4877509380763cec94892bd21263dc402792aea1274aac888802f0022424c958d0a100764ac479d525b90d24762849c03b1e7612748498fab04d2017405480f9011e496c3e452ab80764b2479d5291a22a4aac7b89291257b00ec79d83ef22054a46881803b1e764a447d592bd25974444964c21121a94af601d8f3b093a4284958c20521a94a4601880f925214aae01d8f3b25564abe839820b21a9414601d8f3b07ba0f94828529180ba4a42955d0d5254307f401d8f3b04224444949c25f23a94a4691b928ba376023a937c7a70fa2032292ed2bf2141493602082bf037948e62c081d0a447010c1f181bd0f52483290ec2a9071e0c3290ac4c90931480e098913ea3d7055408b51d58aee073a8dbc4552521465e021856d22a60afc42f87bb0379454e23283bca0a349dc8774f7389120f9c1ec47eb8b3a4a82072c8bf03ee074442b81ce80cf160c0e8403b80ce428403b822100763dcc8c983e88077019c8509295222a088403b803b1f56440c034923710ca48748a98f7101521fac88780fb01ca09a40f982e102ea414481847eb80ce428403b8221232643bc0bb8fef22a63dc401c803b1f564a5488a9103246e218c8c384650fd60ef488885590b42102c34285e4a327012c20380a4a2a700ec7d5806721424a5488a9103246e218c8c3822100ee05dc7f78045014a3dcc2058407222222148774f7380ce428401d8f72a29b160c0e7505180763eac03390a1252a4454881923710ce0b7c0bb8fef021201a4244814aa09f0424937814a84ff097c0e7406782ea40c488181771fde09fc01d8fab00ce166c3b7848910ce0b7c94282e521a93e163b784890f671ecc4334973821202a401c83a924061dba13fc27f20e2444213fc27f07d343bc1f0910284ff0f74219403ba09e01cc01d81fd04fe43bc7c0911100960294881905107ba05d4818806d09121dbc43382df250a0b8486a820721420a040f9427fa1aa25cc1ee803b03fa01cc7668ec904fe41cc0248f8522220fa482882071ee2)) (q (ReplayFast.packedGroup 6 0x4cf6279836f0ec54cee89b839ea67305ec0cf5173a2e6049299bc5710bc94cd638484949d3f12247654b33966603746254e8d9d1a0fdc74f4e8d9d0a0fb47464e9f87c23a7a999c57b0096101c1e55331891228b2997c1610e220c32838c50920e14cb60b08178a6570fbc1fc8e84a5fb014c97e532992621284496481f8062207a993c06307b14c962fb91cca64716348115321875e104a98fc58b0e6616ea98ec0630416024a98dc20501251ac62b486b0a6331514310531785ce2dca98ac17d02fe073c0d5854100594c4e1bf839ea623121c3d99256a61f04c40bc530d895a12bc56a530b813e027453453098766125a983c57b0af211d2982c5150e2205b424c5303873e4c0641a884a82d704cc366847a82cb05940b5802ca5ff14043a784ed10814bf616992f4a30b1afc36885569f1313b497c44d5870e3e22198c4ed25f2461428f425789b6135424c425384ae0cc412952fba2661ff41c692df0326189406b84349def144477b8434a5f30dac0628186a5ef0e643d152f58b02074a979c709242d4bc60f3830ea5cb1c74972439d873a4bbe8968776a5db209413941f58b4e07d2975c45d022d0656284838d0dea0652974c07b03e54b9e31792dea5cb058418652df871a14243bc52d7883a02ea86ac57d039d1dee08c90d4832b050c3bd913503293e262808f8891eb1abc47a52d58a1e1e12966c5fd0ed54b2e0f79200a56f1ed4439460f8c26183c2ab517f8a0a45fa958c69d22a14aae1c08776a54b23e481852a186d21abc3b04f718a0e0e343748f7120614a46071830ea517070416a52878c5e1de293fc2a905b1497e3718137061d3eae2848faaa4bb455c3b151efa3de1dda92dc13108f123d61b488f50ec1490641a8800a37707d4325842ea303116408b517f8dd21dda88bc5b10cc944462fe8762a21f070416b510388aa125a877c1d70eee47bc17950d58d3a0b62850c1d705e5232631788c8a0e7057c24d48c991921de2838c38d0eee44d40c948f591ea0b2a828c45508e9062605e8188a08f13bc3528760a0631a948a85003a2de1d827f7c6f50eed3eae1c38f898dd61dda7c3c2a510793dc68b787769e9f015491d4f3b8af21b642a686189ddb04dc371830c9dd315dc0e64ecd9d9a3bb4037806d1dd13bb67668f0300d63bb2766c05f00c2018c8034ecb80c20fbc2cd809323760f62330c465097a466c020885b22a511b6232804122fe0ef2214c5770092073a1f4d2d3058220e20c0c5731d95017602192d32302490a01dc3e90cc20174828803b1e763b347648429084e06040178035006e00cc83990ef1fde15dc23692608303414402e910300763cec212910f07d60602087c10f00590fa61ee81810cc20fa401d8f3b006a08a483948298dba1b5c15492a48303198402e849d21424b7c0c0803b1e764a34881466180763cec92d91032222163401d8f3b07e21984017803721de00cc7f780311ee2476401d8f3b22220fc42c68869115e20a483985832222060486a92b9222e0b4c12f81d28cc300ec79d911107e21634920866091c701ec7c44661830200ec0498f3a84fb158401a87cb0f9246c48a5827d037a400c1b282330cc120a601d8f3b2222440c1f8858d00c600d47a7481fa5ce024a330c58f00c2400c8fd82a5070609e4414881e87d3238c01d8f3b07d241cc01a905100ba038c85080610302497c33091029e9f06049314ecb8b3a19ac3a485e28cc31984471c03b1e76440c1f8911120a2167401d8f3b07d64b2c94843e9a0a200ec79d83e907ba440c1f883eb2222443c2ce85770cdb19b42f243e987d2440a3e9d27d24850fa601d8f3b07d23fbc019905100ba038c850806103024a32299c19702dd11fe23492b687d341441f4803b1e76017407190a100c2060423f810d0cc21f2429980928cc3414402e80e324b914ce01b803121de3dc405891c087d3017403c910300763cec1f4911107e211fe828805d01c642848188181254e43521f4d05100ba038c850910300f240c400881810aee074415b90d507ae0b94408863506521cb47a7418180ba41440fe92b101c701ec7c340958b1e1cfc811405d80763cec0c0805d01c642840b890d5206211fc881405d87d2017407192b080bb14cc7b88fab00763cec02e911125ba443c07e92ab0129017633085331ee200ec79d8fab00ba100c068825f25d1025604a866181c6428401d8f3b1f5601743e4914b0fa644442c786608fa71f248c785331ee2038c85092dd221e4aac97545338302015407190a11f5600ec79d8533222208242c787d324fe445c2ae84030e72424c94385ba8fa7038c850803b1e7614cc888858f1f5608241ee90930f92452c02e8661a3f6435407190a103020b940b890308a673eac01d8f3b01f200c407190a100ba440c2cd83ef0a664a2c9504533830209be2ba88e2836f00cc1fc915283033fbc01d8f3b21aa038c850820500663eac02e86610a5a060488780fd011a1f2c3e491b1229607841348533053a092413781b720e514ce339905084df00ec79d8fef0066038c85090d5040a3eac02e80fd011a1f2c3e9824904be3dc405480c883031984299852d1fde00ec79d90d501c642841028033034a3eac02e8ecb25da411c04988fd0f961f24134826b04de46c48a5829f053a47ec12482e3036e41cc12f81c11ee202a407c87ab0302) (q (ReplayFast.packedGroup 6 0x134426f8465082611dc1148ba10272023c07c8e09093a4d2209cc0911d5e010403f804901a6104c34282290aee3a440298e1908ca376c031802f07ba1f2c3e49187231e11fc9058ec51d920784722404181a63a4403f83dd01223abc0208eb90816376c751803700c604e41a487d703fa087c1a9809286930244757807f00823ae42058ddb1d46018c1ee8e19069207f410f929b06a74afc731434980fe0f740208eb901223abc751840b1bb6018c09c8e1901a63a4423281e10aee39e40f58ec90b3e1a042f141eb8e6e4c420f0c72d0e8a4c4401d413980823ae403f80911d5e3a8c2058ddb07ba034c7488ec524e621548c7920b1d92217c3e7885b2336118c03180371cf21cf498d80930972398c0fe848903d501060d580d31d2201fc0be84d909a2137c0bf81391bb63a8c0f08ec508ea118c020809b02e600b471793092661010603f81391bb60784762873901a63a44751858d0abe06ac1ee817d06820d3c0bf8e190082454c7fd885503fa463c3b78e2f00ea00b42a082d903a1078603f81391bb63a8c2c680d31d22157c1ee8e790e7e078470c8ffb08da07f410384870912398c76481eba32a38ba0f0c0a30fad04e606980810b56104c03f40d386a60244757807f080e376c2028eb908820244757807f080e376c0188ea300c6101475c858d07ba498a044c73f1cf101fe069813900fe38240398088836f15ac162905e80ff04e4069807f1c5e01d4044cddb07de3a8a03fc07f03d604e40db8e91011207846ed8df30072202a0f5c1eb1d4604dc73184d906920d3c26f84971cf20c2424482e5156901fe069807f1bb63a8c1d481eb1cc606940db8e9100b607846f980a902ee39e470c848905ca413a1a9c1e11be501fe0f5813701a6035c040807e83d704e40db8e9101a6024475780771d46376c1f88eb90aea168411192ce8273034c4b98ea3075201f4717807b1c1224846ed8353036e3a4402d817b03c237cc01880f9212602a452f891d14d21f2c0f587ab02722aba4b9c9211bb60d4c0db8e9101a6398c4b98e0900f207847518e2f1be600c474f49739cc624846ed8353036e3a44751859b03c237cc01880f9237924861a9817b01a6016c26c84df00e601dc03a8e091cc63a8c71784970b3612243b78b4315a221ac06e921e86a706dc74880d300b60d4c6ed807300ee01d47048e631d4638bc0f08177034a166c6f989731c310d4e22083531d7111061088e7886a707f40db8e9101223abc2ba92cf0b424d220dbc1b701a6136426f83531bb601cc03b80751c12398c7518e2f092e166c244876f15a2218c220880b82ee38621a9ce7906a6398c0488eaf101608441058eb91c961a143f4480b81a60d4c7318037036e016c04987c9231e034c03e8e2f1d46136426f84890ede125c2c68b9504463ae21a9c037036e034c02d8e79040a4c6c3e587c90622461c8a5918f115e3a8c9398097012a3b147648eb90b3e1a3c3a2912284fb15dc34282290bc906de1f08ea281a7034c75c83531d220fdc0db8df301a63ae41a98e91101609f470489211bb603e4566492190160d4c74884d109be011c23b929d1c3109f60488eaf02fe05ec21280f71d860a0475185891cc60f8c037827d0412080c6ed80491c95202e1a98e9101a63ae40bf817b101603dc75182810b1a0f8c731806f04fa07f410480a51bb5202e1a98e9101a63ae4704880b07c63a8a405c3531d2206dc6f9817d02fe248407c8ddb014a07f411381771cf2392c8cb8e1886a706dc6f980d31d720d4c0be834102fe0ebc8e08267101600b475183ed124203144c5427d82fe05ec13e480b82fe05f48e08e4b01a63ae40258ddb041e06dc6f9817b1d4616341f88063159a03e4704827d81ee09a414091d9244a398a0dbcea301a63ae42c681e11d22157c0bf80cd01a200bc022804f0492376c7258063041e45ec0db880483c301448f341b7a31e4b42069cdbd036e376c11680d2836f02447578dbd25ba3a440bd8037036e09f4731806110163a8c1f2859b23b62c1c8de886b102a078413480dd23ea3822405c2011c96013c12f9314836f36f40fe80911d5e4b7474880370452392c73c856d23fa202c8bb81b71c3201348f351fd8ada05fc8bd924d0492386402680ca9b7b3a8c6f9817f02f609f4731806f0b3636f48ed886310d6461c40a87cf23fa078413480f71c12424c6ed822d014a4c2c06e8b06a3fb07f49a38ddb014a3e040bb802f00923a4470c92e11c9536f61f78ddb045a3e041f08e9084fb138c26c849d245e10d2069c0450149024627184d9086e10b40488e4b086e034c0398ddb00f6398c1008ea3086e034c0398ddb0122392c01a80791d3e38ba069c4e309b205fc0bd934f01ed02460488df304be013c0bf80d2812310dc9a68e0901224d4c13e8e630436486a13ed3511bb64d1c9a54091a6a2376c01880ff269a36f472593551d7210041078561267e398c03091fd04fa024299fd34d1c1205fc0bd807b050203da90dc07b24364cfa9aad34d1c124d5424e8e62a6ab392c9a993511bb608049a55353a6a20ffc6ed534ba6a2376c030803101fe4d2c0485351a69a382421b84e309b24d0c9a7c28708554d3621b84e309b2035c216534b8f92463c8ed8ea2a693398c9a3c2051cf14d162848192a68705fc0bd807301ed4d062ad82090b714cfe27184d90855) (ReplayFast.packedGroup 6 0xdf444c823325da211a9b3cc7723fa23ec6e4536589e644ac6364c25990a30949b1c4f322554d8636b82d8a6bf13649ad83630522302490f8cf6a6bb0c745c3535ba6ae067a9acd16507414d5e0ac8e74a6ab44dc1d05353a63a0c9c5d2535185b63b2423d44d989b21e9258dc37d06fe2c6a8aac15b033d1e0e1d0884906e21dea26cc4d9198236443c1829d22aa1c2c3c0877f0e8e0a7c0e080a3045e07ec0cf48cd81d600b20fdc1fb119a4c8603d8338984747f46115155a542067a3c1ccc11b221df43c185d30d961d2a3c1cd91198213643c1829c91c7238c466807d03352c1e4448bce8f071e0c3be8755160e45541b192f30742212447892b10e952c1e1b882a9061a0c2c2d2807d03ee070484985df05aa1aec583817326412c1e2d281ad160e155c11f835904ce0134044534985521dea8aac5df053d291e8aa82da89b31e949a48d911982485c0cf874309b2291c73a82a1038a05c416d4b4381d200b2523c77f09b2362c52380f526a22d0c121841b0a7a17ea9a8c3b108694d3e156869aa69319446c841e183c24ab2939c053039d2cd63df884c948f22244c94a45948a291c2ab44d98ca213643d285fd06c6231490b870b166a13cc929c7631c07494c47c48c5872e4a8411d80f51cea0a3c8ca828c89b308ec1b8836309b2072413380bd0f4a1b2c16b82db055204649a48b35074221243f9818289b319441b887a524e6137c1a784d109b2138c4628e030e86283c16b81ab168549ce3aa839706e245a4507927304764d3620d85faa6970aac01653478a364d1a9a4c04d072e146c8f4934782e2066a944c71b25114d063e0884ea67f136c215533784820a32497d169125e0d6259ac37f06f62cd2998c04f23a94bce1be92f2a64b45941d1531d87464c6e42487f323fa302298ac23104cd4bce1bd8c4ca5cb0ab41ac52e181ba064a96ec53f0a761c9a968d1d705b94b3e1ac9169047e155a95fc3b108554af634a8556a57701dc0f952b58fbe205c0838219017a06cc1334247816a091a950c51b07321e12948c64d0aad4a2638a8556a50f189433152739686485a938c70b242d47961b191e5074549a61bd87e0a4c7454408c869d08f5496e2838192a4a71f0c1d0524d87220d6213fc04f04fd491e0a192458a0e0642912c11908f5488e098847aa43f0dec1d088490fe647f290dcc2923fb13cc97c51f5855205641864889911213cc47d92f8a3cb212447884f30ec547762ab870f03e20c2a8ebc34d04cd47061668266a37b04648ac51ad84ce08ec14f42538366094a387c7050e1e155a8d5c825108d18ee31d863d0aad3dfe1548f7ea307144421848c9871623228bbc05701953de63a78f7885f30f8c17c4ad188062b42490c21d124145ce2c79340a2a7018498d514d87de4c72891c069235525ce1fb897290eb0f8c43a510f87164a1a534c58914d143561c992e4812b081c04a509386e2443a7fbc4031fed3dce0368f7284e3018413842a783520a9a40dc1a9103508e60d382388f8b069c3e24819834e20623e3c1a70f8d20fe1d5883e88330eac20c482b875620aa416c3ab10593a8e2848ea29d230e1c7484dc586de371282fc043257911fe2d1847e81a7088c069505989de4a82827c3f924e5225603688949fdf1ccc8eb4e758a3239d2764c057229910a61158428886710242194ec580ae4792761c38d0ffa44cc2848ea303223ae6371813709313abe295844c9d470e343bb477b86de13cc3f988f1030a1dec8a84e9b83ce4802748c5051fdd3a1627892f89cf314243fe913303220ba43bb4e75872a03d40cd4e638d9a11e272fd2f30f49392e0b692b485d744cc3ba82eb1079391618d83a29c5f146c1cc878502b24a4419c4e19815200e48b94e099eea1dda6f9c4c909a6376e366925a9baf05641c883089b930d8c8234dc589e6061a6dec1870ff623e43b14b438e0e4a2219cc39924e10b8e1bd823307360ce41718272960f15e499242f9806e157c2c6809311e61f2c3e49187231e0ef4252932685ef0be419982f695a3157c9398739079929a62ad90589317169c45f4973840e4aea490c0770b4e494a1a0c5792489073631386f880830104130857d06820d3c1a982d9039923a617281e29147228c74d83f31d09228e1f083e71d1121760ba8498901701cc21645f780de17da37fc06f11d119e601091dc8bef166c923447f8bee1df433486528883460c3b1435380a601fa1a4c05700fd04e609c8dd71b8a081c6e441e190ba49a209cc1391cea082472941398422081472f40d38cf2168499b4091914610d2047c40d014902260be817f0a9e1544016407f84c24352020c0911d5e01fc0208e4b011e376c2058eb90112083473c408980fe0244757808f1bb63a8c2058eb901a63a440208e4b0ada0f7409c918711520224906413980fe0244757808f1bb63a8c2058eb901a63a440208e4b0ada010c1ee817d077a454c2308e19008e04d415b8e790e7e488a047cea301a63a440208e4b008601fc1ee84d909be023c717849702724c7473c413980fe020406984131d463a441ee87cb0f92461c8c7927324161dbc7628ec90b2646b43be8ec2811f023c0208e4b041639e2047cea300c6034c74880411c9615b4021807f07ba05c470c91530dfe4a6a020cea3008201246ed806300a638640278df3005e034c748807f07ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4641678219033d0b3e1b892ec843306cc0e382cf0a6e08645a180f91f2a11a47c852e19a1e4b8414e4bcf89f24442471c373179e0314742818318ee046436982538ed60b6c2fe825283f707ec47192a0a5c3343c04592b525c2364298dcd8d063a33da314c2370c5209e2970d2e1033d4bb6133876705b54b869798361074221243f987a506e205ec1cc9169053e07049708187030613c408c8d770da60b6a970ca0f038202f4970876725d94b860e0839926e2424c16d82ab25c14bb61b8826707320d3416a8127025a4b864669346868f0d1c13352b58eaa1d4c6dd52b183ce375a613cdbb190e309c86a837d046636c41d088470ffa209490fd35f16ca05646eb833903aa035c139521b833e05ec0ac8dd707220d6418685a7047e19e40fb518b825a0b52888cd771d0a3022687c08b231636425f6c4f1030d2efe375897684a312fc3bb408b81164d6c1284b1189b2067a045c08b16220d8c604921f1112343a588c08b04a20d8c5df838117da0aa458883a09ddb484c7514b11871e211c42487fd22661fcc9ab8b110a1230767518eed03212fb65df808b04a2067c1c08363074221243f9884722662fb474884d9183939166eb819e9b6f04c41559384977f0944149808b04a20d8c5df8db724361fcc42483a106fe4d5c5b34db78f1a4d4c6c64d6b90920e825dfcd6b177e345490d91651c8935ae3c68d112639358e0ba8339033d2ee60d8934a8117022c3b6875b1ac61e822d9c381177113660ad8e74811709446b192b11b6e1d6c15b84d91ad610f411d837109e64d6c68a828f177e16cc04583631c8a0c6c424884d256a23c488852b1833e0944462c6511189358e148825085d74ce442b425185d6094414e4a4782321a74523425184a20bac1b18381074221243c1c8f125621fcc9c8915884a309446c842eb84a20bac3c183631ac60e041d088490fe64e1c1c083630742211c3fe86a310921fcc588836307020e84423913305520e446eb815903aa0c34371877709fa066c06b92ec9ac7322444c88490fe6486a3c1c65504a20d8c6b18c8907021e0a6b1cd6305d546f621b8104a3571d6411f8358a0b70dc40e486cb05ad358e1be93688d47142497042eb8d464c6a13ac2eb04e9308e9a08104977323bc47c8e7910a12c6e1b19354917b17643a546a3833e1a8c45e49ab82ae416a45ed2f30caa0d8c3c146a3913221243f98363237a226442488f10d46035c1b88251052a364495882d905b60d140d98fe519ee2264426881710921fcc42391331d222ee46e2831b03ae03e410946a3a5e619541b186a30f070e842798371049221249bf87f311e237148a887630156158c45e46a386c6226442487f3237a22644268817109223c4423913306e20944351829525624dc416c82db068a06cc4d58b1b19ee3a445dc81d70f052c6e7f2815b02f22c1e03980a48f07358c5dc831b0f0526ae68a8d6b177e0c6c0eb87838116084a351c899109223c442392f304a20a5435185d925621d2c3718cf712ee2e92351c75b0f3d0946351878304a20aa486a836326ca2c6c1d088490fe64e245838c2284a34bcc3518363074221243f9878318462c1c8de836325e61a8c1d0884911e21e0c3f992b105b606cc61188211812181c11982508f074e344d582a916361e0a4d5c39305520dc43aa875b02f6375c0ac936d22d20d640ea85a50672189411e932101ae03c40e082d52356049c09689ab00594e4608c8a46a71b1a8c9798363271a04649c7d35922b14e3697983630742212447892b1148d1a8e31f86a2a3570df413d91ab11314e2e0e486cb05b51a8e351938b055243549b28b1b06c60e8442493890fe64e1a9c4c84710921ff43f99388a6cb0aa46eb815903aa0ce406b92ed26ca2f3a976d2ed18114e2e351875b033e4db61b8839305521d540bd92a102b245a4385871b0e2a0ce499081c121260b54093812d026223342a086d68d471a8c9b6538996224d7c60ed1fd18392c468fe8b10a70f47f45e74beda3fa2fb29c2c1512301233607888cca707050c283938187364dbe89b819092ef20cc41281d706364dba351c19f25421e34979865506c60e8442488f112ee13cc351876292ef4bcc1b183a1109223c437184f30ec633dc1b183a1270208d411b8337034e212447887f3108e20cc124865506c613cc8a881851b8a158c06182950c12344445982f521420bcc035810912ee1e9a351c84911e21fcc1b88249190a45446e2937f0d4602fc45ec5f10f8a22f4304538186c60e841b8937f9092211c3a6877b054620f29bec33704da0bca9bdd2710f494a661c4819281e703cc94c537982fa0aac8ad537785aa4dd634e811926bb13cc1b7935d03094dce212840c968703bc5a15371838e04b416d535f81ba0e2492d53219bae056499081f6a3774ba48dd535d91f64542612c8230fed13669af8cc109b23644612819f26364bcc1b182950742211c41988250f1a344431f92a10dc62e946368cf703ae428417b8337026e09cc06b8338a6374bcc1b1931a9a2334449ae8bbc9a230c9c18d8d10a6df428419b8272a6db4d94604536b8d3a1d82309c3710c2607241334c2586c6309458d936926374c6c1d0536985521e0e1b18782a6cf0e843bd8848984b1e341c982a91bae05640ea8339061a035c03d871b03ee028c14a8c2518124bb49879366a5db) (ReplayFast.packedGroup 6 0x159e15886b90acd09ee08c8137222109de13d833504ed502e388940982c2126a8b6d16d0ffd501e288923ca6074c0c44554058aea11eaa01c6c90d724a42a00c2c522a14f2e1b384f10246061247ac4f3024623d2923c455279520c61c292468037006c00880cc8feb0b147e2406780ae019a163c7f510620b1a920c7f311e24564161915085eb050c28382f5248206429ffc5730db14ff61b193c5a78a0e6a8bcd17919360c846705179862e0c6c65342cba2f20b2a9fdc6c90aad4fe6012801701991ade1d983af08e91ace61288468a631adc29886b2a523191c94853f780aa0b529fac2d900a60b5a8c5c1c3231539e673c87f0a7e714241c68190a7e30dcc36984f90ed54fbe21b842aa7db0e3473c53eb808a41aa9a2c38d26894f7e9ef804905a94cde2a485a3266e00b29f4c37b07354f9e2bb857305b54f96371849a9a231444688454d8a9a151439353e3a28e1de296bc24125ad4f863df865ea7bf0b549e681cea3870aa436586bb23b9193e3ac91c282d31924327855682c705a40b1802ca7bb16843a553db85524ac2176c3870a123a8c1768190a5cb1d5c97253d9809a013c16d53d7a25a4f561af83a0a7a70754184536ba6d60b6a7cac3911f294f465058a0f00594f3e8968e90983b14241c687fd226630729e6c2d50b020b629e5c6e3093d4936154924c984b44cc7514255984a095213ac38b104a09d27c8c12d1f214f261c083a083bb07740ed92b684a30e0c899883304a220f29e3c70b06194f168ab9150a787449448253c1855243523d6c7ad01254efe0628100848f091c1ac43d589c202dc20d83d49b63111c6d84f079dfe3bbc1068f06a77b13742678476a72316749c853af8c8a4eba9ddd121020d2fb61b08beca7731a240f053b788ce1d02455c8b711554ed628c9162a597057496553b3826e39d29d8c5a50ca54ebe32591849ddb1b8c09b8eeca6db167c9b687229317126c03b898aa75b189496f53ab8dd241c29d4c119274f0dbc8ac534f88b61c0c35d934ea74b183c9a685568f8f1f1c3d753a382ea126a9d0c6510519484e1c6850924264b7a9cfc0f505194e7615483089b7b0dbc2798dbca737233431c477f8e4e1dfc88153998992133421a53978dae0b5a9cac4e108694e4e8d385e32723167c3c2534b826e4d2a9c6c51108550a262888288a71315c42b992d080f7169c03d81f6a54b0dbc8ac87fb254904066e2912102014e1e283838d1d22050c909537f87124c729bec38b22fd4db629f85e2a6d30b341ac5365919a0aac1ac535982ea0c329a9c23f26994d2e08c8178a4571464466819b0862055c91540418082349a9a3c0bd243d1e0e1b78782a68301dc6cf533f80ee22fa990c3dd0b754c7631786a3226a4b7a98dc4670ec14b36282910ea4370e548ad4f958e2205b41864d11a45a125a0fac1f503e601f424d4bbfa3a21ad25d2c51b073207ea35fc849113113461a682dc84330d8c3b042138e3a1e12045c63f0f0901fe42383a280830104045807f07020d841d088490fe60862020c6bf051e1afc04582130d8e0dcc3a9807f174a0aa442b82d709a24b340204ba586c20e041d08847226633dc7488b111b011afe04582130d8e01fc5d281c10d7e0b6a5d2c08b04261e4c14f421380fe084c35fc13102320d8435f84f11aed1afe1c08c268c1b2124305c7f303090bae0b88e748427022c3a9821305d6022c1b9821305520b540e082d90da21afc3a9921a8a5f1834297860a8427084c03f876d05221e8a109c08b00fe2e9410948e7a2ca239a5d2c37303820b541518cf71f2a31b41d1884707020d8441991330e9e363441e86eb04a34df43ba4213974a022c03f829f19ee34441d188490fe6211c899821307023214375836104a1084e68883a310921fcc423883322660dcc1c083612636084c16a82db05461b4c85086eb17da369a109c1b31a220e8c4239133109a205c42487f307024c6c0eb8213177e03f412f86871eb94c6e5de86eb04a309440c34ba5811601fc14f8d11017a185490f8cf718da0e8c0d9884d102e2efc07c8ba503ae084a5dfc84707022e945df8d8ca5db1b34970c13105b54ad62d1872aa43f0dc48eb82d4a22302040bc4db18bb21052687c36106fa13c4613d359030901fe6c8808b0f0e01fa5e7c6cb038a0b6a045c08b1b1d090e121934c85134cfc24b4253883619142fd407f81164ad4687807f04a61e946c882a906e6067c1c7817b02b2375c1ac828906711da63ff935e84a7022c95a8d0f00fe1da412948e38a0e44ea3b4c7690f46067c1c982a906e605ec0ac8dd706b20ce40ea823101ae0d8447183a106fa31b2471c361108e212441287f310422f3c471837d04e51da63d1819f07260dcc154817b02b2375c28d916906b20c342d3823f2642424c3b491632309094e03f82a901164ad46dd8c87072643541b0837d1b624ce461383a106e2211c1ac87fd104a08c490f407f9a1e01fc98d82529f2b0c746c64f9183860b6a129c3a310921fcc3d2821986c208643f98bcf10420dcc8888c090da603141294219823204c40c2818309e2031460a407f81164ad468792e10f460e5c9bc87a506e20a3c688933922b645a46c582190da604c427c937105b601fc3b5421984323632167c0bd04cd08661b083a310921fcc426881704762e945078d770b6213c40c38185017a)) (q (ReplayFast.packedGroup 6 0x1404951c3811f4104ce3398132a49b0e047bc503f89ae13842154bf989d62eaa099c13308452ee61b78bf8826740fc099412b88b204aa4d7c17b249925a630a93f08dab13b447641338a3a067c0cb819901e203d428c817b293e0dc436a851d0d061a1c14a92bf24ca4ba45dc8ef9254626bc0998e8b1baa3ab41fd89689773146495f80f101d606ac0e39365290248ac5dc945ea93f1a0c34384230a3203d495f8297291e26baa4ec36327914f669ec91f2a3d711748f5549b86fa4f52a4bc35f27914ba69748d9f252552460b0939ca903146495f9494a68710ec6a784af1aad4c3e1fc805ca547525c5c852658de20f1c7c9857f05b547be2ba9260a187111c20a4db589d613a469c4d418dd61bd46a042fba3de0bea4d7d4952931247e1c08e029123015ca4847c18f8212a42578da48f8336d42508dae8dab111c34184148b2b0dcc8c2876a85c71324a404133833e0664a4c9169292904063438100822f0d8498941018c7e10bc0998293052a1a1c34181170f121e3431f8655261e526c9a18227044202042768517257e035c0fe84610eaa14740cf819702ee0e646db809d05560b6c466869d0daa45a41e5835b0202165417181051232246c18e893885c71f6c3ee87df0f822094478884d11221d8428f89af13e226644ec84c305c5165683e90c3217e42ac7ea859524c9040627692a30202247aa4dc1170a3a40fc0cf548f835606b4117530fa61e04ca080d3fb0202287a9fdc0c5131d49961fb9264a6331bc416d530f822e14740cf819701464c3a967c83113d10aae1548393061104ae155812aa3d70aac8f551bb8a764c623f6c3610eff0dfc1d041338a3a04cc0cf42d39d9211dc169847481ef004c00880f682671a1c31f842f022e1dfc8dd83d5160e04cc02280f50fda0dc414b47ed85aa0d343f68296a54710eca4751bba07e045a3bfc77f022d449e1b882d89e2b0dc4967477f8c7e03c407a8f150a2e4afc95083990f1a065c098903f013e4fec9ce85550a961dfa81fc13129311b063608478a07b449c1d04f158a2e46ec6cf83930f09039e073842a822f1a1c31f8117085d3c1e29b82da822f147408b819e87ab012458341fb8eaa0aa481f41c380d623a208bc6830cfa145c31f92bf0f121e341cc92a101ea10ac26d8f07052a045c0e181fb045e02740bb80eb05b61a3c36b8543119a26ac95141c38c7e145c95092bf05521c6c0ac8dd7035a41b4a4a8178822f136c07a839902f6145c95f81ab0386233415583d505a2065c08b4f078eaa145c31f92bf073203d414b936502f60dc48b480eb292a487ca1a94989df33be481e8f150406083c783503d9df208441038f069e2b3bc410490349df33be478a81ff04163c1a78ad07f04023c5277cd04d207a081477c5499832e05e2a4ac12d2929525e21d8a6aa6cb05ec1b8916904b2071c9b25495824e2332a49c57f0dad52461b8805100aa4b42a47cac115ca2a24a46c37d1c0551d61b081869a6351d46a084af1a61522e093812d01e552260ad8496a90f13ac10c548588763562a41c8450a3d4c368ab83a2959f4c3457784b3159d4e5e0d581b1272d5206266842aa8ff1a74701c3631c0608629cbc5550a864e5aa3dcdc906c61f82690d47b1a6e12b4690547d88763182a3dc4b3095e3462850c383214151e63e183a2a8ef0dfc0c9807f8ffa01faa3ac4a9094234daa39c4db08694d8616c868f26c14fee0cb88cd055646029b0d3cd26c14f861af836314f9308e61183a2803b007400881348d731ae49fd51478702451c8bf4b6787020dfc5b34903a7c2240aa38c6ab059545be8b7876283df0a941b2415d82ba07bc187544f8b021b628bcc3cb08f5332e665944f19a9332e3538cca860345e45c38b7d062a2e3a088c30102214c0e1bd9302a57b458c95e84e482230444a37c69705690bd61c282f4a8db15e436f541182a65042a35c6cd25911a8e1c586a299971a946655469908e4f52a33c5111d8509463a78250a8cb0d741d0546386c61d8aa30c70308b61252a2fc4dd022d0d96119836510393bb61c781e7071a142474d8eed06154c06152837b27d24c04179545da26e4fa2a2dc37506b1500692087fea2b350048ac5303862a4c0aa2cc57f0db9515e2be861885970d9c16548298afe20a298ac1b326290b2e16593caa7a7184430b9288866f0cdc15193d304e55156384923ca8a71c2c3c2545182b20c3aa17d42f061d513e3558da89f0f0e0c7c3544d8a2e155c944864b0f09512e0ea862504ed512638e923ca88f1a6422e82b4a7c70e049f15445a8721de2a21c023002a0332a15c35d28555106051840ea87f0d841d047658bfa1a743b2542d854a50b2a1ec7f3279523ee9e588fb20b150ee0ac8638a8730dbca1c542f81ae50baa1cc8ff120e21469208850a86f109431c42cb82460b2aa1ac045019950ce157830ca86323bc3f8836722b20af48a8542f83aa09daa16c74f0dd60942a15c38128530c8c1cf54278dda222aa12c37b07023452a0ec7fd22664d1496f80d72839508e0518178a8430fbc2cd88fca83f4f3c1d0541d8c4a0a32a0dc159067150662fe869d0ed5505e347872284270e4c1095415808a01340bc424f8576093aa09c1e722d549061b79240a8230abc74d42b9866e0ae4127540f8236047c3dc47738c4a1b8c3b94e2f8e1638baa06c57703a1) (q (ReplayFast.packedGroup 6 0x513c73d872d24a1025e73892fd1c2200cc74f408d87e239c202fc229044e07f40f1861b00be398403091df10260c440468e8f006e0f94049408d83fa08a473091df10260c443719505011a3b1415b873711bd02361148e6100c207f412f8df10062023407c80ff1c0e3ab421285a880bf078c30d81fd012e017c0e9832b1cca156c32b82fe8657017c0e986250e6a162c30d86e303fa01848ef881322960c444538cf108020cac7494401845216a4a82405f8e6a186c0fe8655052a017c2de840107f60fc472d85b70d0e3a2a2dbc5b71d89017e39a88a7115a22bc8a586350622477c712805f05d20ca419582b71d8a395a04bc1e30c3607f404b88950ce6399a44ac89500c2100c7c145b7856e237a04bc89503a60bfc2ad80971cc90bfe39a858b0b6e229c8a582ff23be227217fc58b0e6a16dc17f806111d50bfe4578311114e0bfc71282e9091648ca44ac7350b1619540e980971cca38942ad889d0b76229c8c788951cb522761f88e5a83a71d643a99456812f018404b914b114e204c18887350b16237c15b840311d6024c40f92510ab200bc0e9826104be37d230dc229044e07f46ec8dc71b82374c1f6889c87af1d643a986550cae515c6ee432b87f648c20f1c22906a20d2c184822703fa0caca8295171d9a1d5c3aa8cef07ae37646e38de31b9e0b94391855f0e5a078a1ebccef07ae186a677c7570eaa38b471b8e2b1c525404395872309021cb41ec924926450f5e1728cef07ae0e9c7504cef8eae1d54408881305be0c449198093090200dc3958e988c371d5c3aa8e611cb639b472b87230abe00dc39688f28657089c766822903fa161c1958e611b8e389472d83f119de186c3e44cef87e2207c0498de90066097c70792fd1cd24ae447ec8a70c37463c3b7432b8b0e089c766822903fa0cac2d18ec11bc638dc75583f1074e204c8a58311114e207c04992b91bf200cc769825f25fa3882195c587044e3b34114835106960c240fe87550b520cac1728dc11c5a38ac1f8861b0e4a492c677461b89ae137424b432b89ae137424b81fd0b0e47ec8a588a7102218d429d8229044e1d643a987550e4a1cb4a8d832b04d20a3c149861b11fa54746ec8ddf1bba33c62ad86570b6d23f62c3822703fa23f46ec92511bb923f629d858711fa33c4194551b8b0e089c0fe8ea12a364ae43a18ea8aa37100c6e9432b8eaa1c9439681fd0b0e47ec8a588a710260c44408863505be14ec114822719de0cac32a82952a3654741f68dd8aa3b089c0fe83f106520f9415b8ec4aa37089c0fe85bd1bb20ca40498cf1856e00bc0e94cef9b8238b41f892b90e8638d2195c32b07ba4a9a195c7550e4a1cb43a9951b2a3a377c75e83f124660cac67792ef19e154763aa951d09123432a8ec62f0912342aa8dc4891895546637a8e831cda0b9471b5517aa2e373c1f78e86aa2f0f841fc8dd2aa2b0fb4738551387ee0ff474555118e661cfc741550f87da0fdc743550d82ea38b2a85c1731c295426738806f1ca9541e72e806f1d3954163ac875703560ebc2c18556876f118c1db55038a561e6aa80c58d0b1e396aa7fcea526663a721f2cea11d1e0f946ec54fd8abe157474b54fb80ee012410e80a4a9f315fc98354f795c2181c57254f588c615a435a4597890e165c37e54f38b1e16ea1edc59d07b5078616181e0a9e318bc7bc54ef86fe140c7d054ed86da181c22054eb8e8e17a2a74c84929cf1fcc4788f9922a1539618e93e890f71ad4468887aa9c70b944d954e180aa537e0258178a4331fc40c2480f901e48624b1c96312ce0c544b054dd85c2452c90c533184524cc2a6dc48909714cc612f9330a9b3461c1db51d38b36474a298c04308c60b0429892d2a3a347440de54d780064314a6ac2c51fa9534e85483f91e2106fe02181bea9a304641c0938f86c64e3a977c3810a0a4bbca4e54cf8fe64e9aa41c50129064aaaa66c4f508e93c160ff8f049eeb140c28f8f751d453c8e79182c11e1d3bce77983e11de9532e2859102a9932b8421d8d54a9471404a514439887e10e456641f780ee07da298d1d10a614c1e27a913ea5a30dc40e092d0a52f4c1c30c8759252d49d69d392750321531e15492c8a4bb0d8c303925d27a9531632585170855530e2e3840ca8530d741919146a70b0e348bf52fb86ba50a296bc36703090be603182f8a29b00d48a649fd86c227f28fbc74323ed3dde094938481db03b496b42438c92090a632c50925f531163978f76888313ac220412b878204ac0164265870e31120b5c36118c9043e36686b702d60994087847a81cf14440734c5587020df41bd8c54a9834b6c16a54bd86d6061a5dcc33b061927f61b58bb893f752f44fe84a113f552fe0e382d4a97b129c2568a2ca97713342154c6598ca061a03fc07f268947ae09391eaa973135c21654b78afe0f3a94cc0dd253152d62708430a96714043bd94b1911e147aa39c511092d134e2699472848b09142fd54afa95e2e4c2508b94a95f12b42538baea9571b2ca5554ad91220f22a55c1c90b094e962ab823f27494a8e28092a2a953135467944cd89b6133423c4133826619cc343842ea94f0d847d054a586e61daaa41d4831209528e704851ea9430d84546c3a1151a2122a4fc50125554a8e1b092a2a8770e44a1d5481883a10b2a2fc34506760b5a9b2c36b25d3) (ReplayFast.packedGroup 6 0x1dbc43488af09ba135c09b84970e721d5c1a5875506a20c2439585a30cf2081c73e8a69080239ea33cce5708c63e1230dc00502ea12d671282071c4d072e00294fd00b6072c23188111d31072e002810f09ae137424a8739099e11d43a581cb1b42081c2438e6c800b1ce4a7e858d09ba133c23a805b000a12d43b788671106186c2318e990d12165c1748e6e8c37016c7c2400b890e002c98844b589ae1374267847529fa001424a8739021e016c3a58401252a19e430d8869115e29a425a41cb89ae137424a8e83039639ba33cc10f0e96135c26e84950e72133c23a8401252a186c0a784b59da23a540e5c4870cf1053ea7e804900b6017c1a1835114d2195c91b85ed115222d40a7817305b2072c1248608829f0d2c1a8830d1bfa0a0495d40058b1a016c02f85a7232a00143b7929520da38cc91b8dfc800b017c2d3933f05c2137426b9195092e1b8c39c858d086e016c3a9875510c6219c434918705be466c45785b5096a01b444e842508c6490c002814e913b1ce42c686571f0a118c94a8e94896b017c8ca889d0cae4a54719414f8912369425a8da3029e13ac7ba489d880238c233ac6750fa922568c787590eae25ac2ab85a723b6395a41bce432559207e5ce8b930d5e2dda409c30b040a45f2408ce571cde01bc47547d58eb21d5414193b08e6b39ec1088ddc8cf3118c6d0410f821e19e230dc4dd099e11d426b84951d8e3a4c30d803a8cf31a1433c46ff840a477a33cc7530eaa540a336c05f0eae1d4c3eb93bd0dad043e336857700be1d643ab84cf0356171c2ab8679004e0064a06810f0e8e135c26e8495088a00ac00c802714124f442508a008cdb1a147574621973e2e643178b708c37118c39784871b41127e2e3855680b70f7402d86f12a2d12462ce866c87e30fc46e983ff1d390fc61f783e71ba902468dc8dd507e23a7202dc05f0092016ca0680670122543c750409180be016c0338049281a0f84a878e8e80b7186c03984d709c210b430d807309ae00843ac84e10eae06ac02d80911d4215dc31085568123186c03a8e2b00ee396c0398e05056e017c27084d706960d44a8095150336081c172830914ca2c1406e883716de10d42d786431711016e1f6861b00e601d403b805b01223984716849104d239dc2cd82e503ca204416f81771ff2385a248ce2d1cc2381c1a584d703361d643aa835109ba1bfc33a86530b460c4c760849f1cee12441738b3315691bfe26b93948123186c03983dd09c2135c2bb80908c43167421a461b80be01242fbc3dd014914ce1fe83e71d4111ce23983f307c23a72239ce8707ce3a2a006c8cf11a645143ea800d01910fee2f686570c110f961738b8a87c7503c29c41e18d120782195c73f1cfd0c1e24391a280bf086c02f42718eae1d542d383070e5504363ab87550b4e1c8204bc7391d2d01e63e48311231e22bc8e985bd09021cb4392405f80be025c138832b045239841f1872d00f23b041fd805708e60f940868e1688e707f476091df10260c4412f8df100621bc41ee915287f701e4747803703fa3b048ef8813062201841fc809287cb4bf43a5410d9142237c75f82b725e901e675083ef07ca3a3ca8285a31d7a0fec0d58759075e3a84386870f00c207f423986ff1c0e01e408685328b6f0184239cf511c2d0f961fd8227076a0f942db8ebb0aca11ca2dbc7590ea609843104473806e01840fe927d23490fee030822703fa1d5c3aa853b0b063a3c01b8ea107ca166c1fd91fb05c21cac2408eca87f700dc8e443d78eae1d54390872309020b841eb43e389c2135c1f186870ce610aa1f1c7530eaa1e721ebd24f23a50cae138822704523762138c097044e09c41958dc71b9e374c04a83e300de492a195c27103fa0f5c195806310ea0fc42c6847307f616f2239c3f100c6492a195c27106563a1a212ce93080319fc0e943fba4a219540e98e928657025c1eb81fd07f6157c01b8e5b29e622bc188832a87af1cfc04b4271812e1cfc04b827107ae11cc20083f103fa16dc2fb80310c36156c2ae8ec7084a454a30dc03111e511ce20084730a6d17de2fb95050ea6156c2ae8df71d8e097c8dd45f783fa025c13883d7080216dc1f892c129e516de1f895050b6e00c46f4825f1d8a4bf473488a5114e463c9058e6d0b46399c91b93d91bfd16de2db88f304c2157497e8e6888030fc403181fd0802383c39f8033253616dc212c31103a622bc32a85bc880307f41f8950500ae1094019840104be020c8f98e211bf6168c37f8e1c8b6f39942ad88f2884b0fc49474401806200cc6f243d784e2089c04b8dc7044e54140fe83ed0e7e020c6f185a31bbe0f5c9624271844e374c13882ff1d4909c62ad81fd012e1004a8285871cb6109475585a31d4e16dc45388af22960c441388e050806207c6f6825f016245da2dbc40322e5109639a88b123bd1006a82865503a6396c75280610ab6195c75385a31d56100c475432b8806454a04bce71012e08a473b4097812e39bca8282271b96395403081fd07e2078c92591731cf60bfe33e81d283c7161c32a81d31cf6195c73e85a31d061ccc9259250812f39c41148e77044e372c0fe82f8811b1d643aa865304d217da02fc05f1caa389c1138dcb045239dc04680611ce2492c73882271b9608a473b808d0b1e07f43ab8753114a39fc04b81c104c2)))) (q (q (ReplayFast.packedGroup 6 0x1e74e8005800a01a40038def09c2135c0274007800a001c01e8069012e3ab40678eb505fe3ac42af805b00be138426b83bb230e22a473982070e76397453480951d65033e2af805b00be138426b858105fe09fc7588def0776216445b80cf04920fec75980951cba081c73940cf8b02017c0e780491ce608446ea4097800a40fc002866b0eb2167427084d70eaa0a1a034c0050eb2138426b8755060e01a42ce866f050d01a6183803d000a109403481d31d76159402d87d51cc2025c06781cb1be101a6212800500b601a42068d5480d30c1c21287d5000a074c003805f09c2135c32e8e6504123774034842c809f013c12f91f30859109633983068397390c1dd403d800a1d643a9803d1d1e15dc0e584251d25072e01e8e8f000a3a2c3ac84e109ae1d540e586550cb23a54221c59d050f194c143842c8397072c183c005207d072e01e8e8f0aee1d643ab81ab021f16742ab866f142d025e27094b8807b0014745805b00be16340878e01007a21944348877115e0bfc749865d10a6072c6f5827f0b02025a0e5c0fb0885043e2d58007000a017c0348dcf0412395c071903e80d30124039808e807b01a494f4007800a001c3ac8753007a3a4c2be86190cd240fa01ec05b00be2e4401e8306812b038c216403d800e001402d805f0eb21d5c0d58577012a00f474c859f12de155a04ac7590eae25ac2ab808d8b3a40fa01ec577000a001c745805b00be1d643ab81ab021e00f404a86591d2a16743ea808d1cad00f602f803c821f19ac81f4095812a25ec24f8bc0812b17642e1897f0aad00f637184d70eaa137424a810e800f001c08c800500b6017c3ac875703564ef40e58581007a11945c989710129072e0038119277a001402d805f039616ac20684651725072e0038119277a017c5d0846903963afa087cbad0dd22e8a003c05f099e137400387d708ea043a212c6190cce40fa183c0050819043e02f810f1741072e73f805f12de1d643ab834b06a206ac2bb85570b42167c1858e691da60b9c5c2410f80be00144b7805b17221d643ab84d709ba06ac20685770aae171c2cf8ba9092a12945d140079c22001402d805f06861d4c1a881ab277a001c2c08577279a387c206881e800f1d643ab84d709ba001c24a8e21090e1cdc4ba8b9517760256a618556800f025424480071c16166c8ca8e0e812b4ef43ac875709ae13740878497232a383c0e591d31c2e21a4457809483971d643ab859f0aae0f5c4b8874508c6387a087c975172a155c2cf840c800f1d5c3aa84810912382c8ca8e0f00de476492a886905c222bc39580950b3e385a002c05b00be0014003858d03961f5c01e872d021e408c7fd88a7231e1dbc70583071c4246548ed8e0e860f1634183410f839616043ab805f0fae001c2c6800500b61d6426b84dd0356384c737810f092e38a403684890ede4a9c4ba88671cae155c16f85a7250a0ba474c410f8396160402f87d70356016c08780051c2605d42098dcf00c64a6c3e4918f112a482c74c41cb800e1634002810f00b6017c3ab84cf0ea61d5426e81ab08ea53f421280971d2e16ec45388ad231e18d43b78e290396119c70981730826373c40f920b264e0adc74c84811cde2254194853b244d072e74b84dd099e11d402d805f06860d445c9841302e6384c0e58e6e884b001c00282f90b1a016c212846308ca39fc6f08e1f0e7e05cc81188fd1c69109600394fd09ba133c23a858d000a043c02d805f1726104c212817308da39fc8af8e1e88db2294a6c88a8884b163426b84dd092e2ebc2448e270e7e396443a4007800a043c02d805f09ae133c26e8e8f000e11d475f84631726104c2128173092e38b42448bae884b39dc75f834306a2385c0e5c2d905862dea003c10f1d1e001402d805f0fae00f49de8e1708ca2e4c0e58412800b043c02d805f000a001c7478dd900c6109423687d71c2e11940bc93111cee3b0410291951cc111b6212810f000e3a3c0028dd9006e016c02f8ebf08c6413c42a885b10be463c8cd87cf2416536c7608e2d232a39848a98e76884b043c003872d007a3afc39e8e76800f00143ab84d70eaa1374003872d0e721ccc01e8de11da6082488d8e68807b160433640078b1a001402d805f000e373c1048e570cea100474a8e9314d2229c8c7920b0ede3a648ca8e28800f001c2c6810f000a104c6e5840104121cd472a803d1cfe2b4432a86570faa39f201ec05b00be1f5c9de929d1c21001e2c6810f000a104c02d805f0422081c39f8dcf1b8e001c3eb93bd253a36fa003cdcf0826133c26e84751bc2118c7c28d5f1b8246543a54005821e016c02f8049000a16043eb866d039e1cb40e584250abe001c70882071c1e100494a825f1c3638746f28a69007a45d2212c05f00b6043c00287d70b0219b40e5858d0e5a39bc21282071cae4a5474a8a69114e463c3b78e29232a0c1c74c400780b6017c0878049000a1f5c2c0866d24720adc0e5888510aa463c42d87e7246a001c94f41cb8e5a3a3c70b846502ea38b42448f850a5a11b20a7c48711ae07aa002c10f00b600147478ebf2a1a39dc39e8569091211b40bb8e16800b001402d858d03961dbc71a805f1cfe081c39f8e69232a100494a8ec7029e3b3a0e5c05b10d222bc73f82070e7e39a420092951d8e29a47674005800a072c30d805b0b1a) (ReplayFast.packedGroup 6 0x13cc1de83df0a3e13f423643bd876e0ebc44783bd08850ede0c78469004e100428883b709422822200c18f08d2009c21284f3075e11b4200888e88db0ecc28f84ff0a02282499a8a2a88d7177c0518412876f0ebc27e818f09e613241db851f111e110e1f48a00876f063c23483af0766110c47d8a2f076e1ada1efc51f09fa0f7c50e4425831e11a4212846b099213cc3ad83af09f628741ef83e9111d0f7e1d9851f0952140c1ef8a0888d728742358119254a4e9c50087fb11f2454434e86b688d70ebc1d984af08ee2802234c52b075e3a2c74483f4884b292c279875b0a82154c1d789350886010447d88870db228bc47b847b224a4ea20c7c18f13f100ae1c0839e804f00ac0108019004e4f42208c0a30bc5063e0c7841110921092221c935008226fa212c4370762283c4f2949d113214342158a2b0ca2269a208c3af08031fcc47883e9274e45442338a0087eb14942949162831f063c21b83af081e13f41fa817526110fd628084ff09fa10dc1d88a43085618fc51c843f1261063e21b83af081a063c2ec83f487f710041fd8a388803128451883fb887e4ca21faca17087e24a20c7c18f143a12a450443e5894212bc51e43cd945a12a451a418f879a063c1d98a01145612bc28993351439063e1d783e90ffe10dc1d883b30a2251cc216813701ae063c28883b307bf52244a543cd886e0ebc3b683df07ca0f341f4c7f311e2498c9d343e5886e0ebc20683b10aa60ecc496843f146217645ec938d28e6058446543df87be0dbca7343df886e0f3647f83b107662f643b9938c877b1fcc47893a708d245421b6c3af076613d41b683b7a6ea11da1b6c3af0766533217fc46308ca4d7213fc3af07fe0fbc86e4209a1220fd41e641e38ad6010c8e894f483a702a407c912280f31b4ca63406986da181c275876280bf1cec1f4405b87be390c82f403d8af20f1c237846b0cf61d9c94b85210899001e02183bc800b00140f1800700d239cc002950500b600f4756859f0b42017a01ec00700d239cc002950500b600f475985a50b46017e74e950703d63ada01ec069000e017c03c80051d92092402d83491d62156c01e407980d2001c00295051ce61cdc39f8eb70b3e3ab2003c0070e5a14ac13f40078412001c03c852b00be001403381d30fae01a4a82858300ae016c17f83ce8657010453643078e1a125217fc2b706861d4c3aa835108c21b3417f8bbd178a2f0c5fc94b285ff08441038dbf1ba6371c0a785a71bc50826003807900be0014033805700b6135c1a584cf06a2137420383d529f6029488a8ddb00ea2e6c8818309096a066c6b28ced02862cba003c52b00be001403384cf09ba001c20391151bb609fa003c05f000a541402d80071ba63a842028094800f001429b807900be001403381d30fae541415b805b08c2001c2028e171bb2053c76085a71cc208142db407980be0014a82805b0412372c03c8e770b3e168420280951d06542488a84612621082602f80052a0a161c02b805b080e029488a8e7100ea11847c28e2680f339c40028dcb00b6018c03c8e832622078e230853680f3018c02f81d30fae0014708950500b61d542d38e551fee08240f1807884ff1d4c3aa86870f35074e00281d30a6d097e3b78e2683a7017c002806706860d4496441cf89ae137424a8dc71bc6374c173848719d1072e1b787e12679033e75384871da10236344925723c61ad203cc7c929ba01e2034c437000a54140468069000a14dc02f806706861d4c3aa835128d61e72034c05f000a3b2414884370de254141a58351082a01a42d39359257501a621b80050de2105429b805f00ce0d0c1a8806928d6135c1a5875506a213740ba8309011f125c3924069800a54142c183af0eae06ac31d85a8800f1bc4002c005011e3a84003843700d20204208805b00be2e441088e70811f01a40028e87006e0204003843700b61d643ab81ab0aee023c7528565234a216445b80cf0492043c753859d0aae103c4fc410f8cb24a02067c0051d0e023c7528069006e016c2b291a510aa452c2bb805f0eb21d5c0d591d50032155c2cf85a11d56396c37f8e70811f19dc0e9406980d200146e9842904923a1c2bb8007086e016c02f875909c2135c3aa81ab05fe09fc7528ded0aca0eec42c88b7011e195432c84431d4d023e3ac87572502043c7534069800e10dc002805f1ba601240478007086e138426b880a807b29a445583fa800f0014003803d019e3a8402f85771ba6102c24880691d4d033e01e8007000a3a84002805f06960d4473880cf0396167c2d085c71d56396c1858737040a0f920e5c0051ce215dc02f87590eae06ac2ab896f00be06ac3ab87590aee155c00282051cb6127413f8e051bda03e449440cf80b6017c13e80959ce20d2c1a8859f0b423aac4098e5a807b00147438095000e033c01e800500b6374c75386751cb6540473881cb0e7e23747fd950b1c55072e10381ce819f025400380051d4e033c0e541cf8cea396a0e5c0051d4e02042d5805b00be39c410884130ce22e62067c037007a156c002805b0eb21d5432a86751cb654040308e7111d63aac2d192af0ca5025e39c832a812b001c01e855b000a016c02f8e871ce21cfc53488a9230e221470a87d7076e3aa2034c0490c4a017c27084d7160e10d2027c1771c2900f600284011d49)) (q (ReplayFast.packedGroup 6 0x24404a822303fa033c041800507de3902041c0051c7238ec27084d7099e137471f808307ae3942067c091012a088c0fe80cf07b600d41f88e711caa542494643f1806a0fc47548e5b25a6201c8a943f1806a018c8a687cb0f9246c48c792d324ae39a476983d78e8e0f5a1edc0910d061d4c3aa87490f39025634185e929d61d2404a83db07fe17a439684dd09ae1254002835106860b5c1f8820b16ee2e541608ed3090e3aa21f8c4dd09ae12541f88e831ce2018c98843f1800a0d441a182d708c20fc473f846708c63844737805523dd0fc63a9820b103e52bc76985531d510f6e002835106860b5c2f4872d09c2135c267875309ba393c72883ff092a38fc0318487262232c43578d66812b00143a98755012a159400140958d0653ac01a85b70aea0f6c2f285a1019e025410582011ca9033e3a987550aca0fc204ac3510696168418584dd09ae12543aa8b9f012a2e545c186f5019e3a0c7368529284116de2db87530eaa082c2dfc5651ce516de34185e90e9200141a8834305ae1d4c3aa85b70aca3ad49878e8a8b6f137426784750ea639fc40f8e6f07f2372a2d2c74927fd168e00285a31c76393c1618e0c8b4746bc16082c51c21160e6b98cbb11f63582299c2e91cd9127e2e487d8850f001472882bf1c41024629980911cee14cc2c18e61000a39246ec820b045e127c76087550ea615943ac84e109ae1d5481f86730b460a1a2c1c0051c92376401a8e7704161d4c75080630122024c3e587c9230e46c48c792d31d7e160c747856d24f606f423082b70c3e1d0c92b8ec08b0700640d680051c9239dc3ac875706861d4c1a892db0afe0b5470b85570db21b7c15f85a70e5a11840a78ec081231d4c3aa8565012114ce0028e491cee0d0c1a8857d1d5a05dc0ba82d51c2e0afc71684d709ba14cc7508497091232c22bec7530eaa1596343852b0f41154e03183ef1e89153e313889a87d700142b0855d1c9d02460488ead1bb20fac750454989e605aa2a0c4cf09ba16fa021c043188914a613484e109ae1d543108685085506fe344856b0e5e53d466788d90b9a1eec6668607037d149e396861e8a472dcc5ba831d16fd0f5e2cf83d6893f0d2c1a886e3061645f2208c37f06c213b481e43cd913244dc35143b3887e3e820cac34d067e0b52013cd271b2233046c094291b19008619383a2803300840cf80191446009c0bd875309f24ed2013c9e5033a009c27683b30822127c5158381079a065444b87c3287d11a61c0943e87670ecc28d9489033a009c23483cc80570d8401542fb854a0bea290c501221d13f621f84c9871653c225ac1190309127e28084ff148512460028e3d08c6393a239c4370c4a4932237d16f25bd0f961be83a0879b0f941e6446d862a0d74a2e8830889713b4225446980321e1c511444b86c253ba21cc4392991110e18e83a281cb00140724425872247d2208c3b3075d0fee8ab931287d31b1c1b982d887bf0aa41c993c687630a9418c86ed05e90ebe28a94888517070416d4195832a147a115c1c1014906564fd83af086e0f7c1fd418f8d9a488a010c1950042112c0ca83e90cd6063a0e8c22b03a109f61b0913a832b008422283af081e0fa42a48541032a1e542084195804211140c7850d076210b42a4854f084a194c14580f50c4a035c1d7840f07d21504208874702ea09f4187801912b2296c520819513b510961f485490a820ebc3c785e12882178a1f4c3af00420bfe222840c804300844fc427f854a23d210fc50b092d008617f83e9043e0f7413f802087d31a1c1ee8eae85ff0fcc1fb83e100420f741d7827f1d1a3a8487982ff0d0e113213fc5490a8241a210fc3af043e437c1fe90dc843f0fb41f390e680430ebc010840107d20f742a4854107de0fe413f85e10bca1cb4a69874725b243948718a0f0d1207f41fc83ef075e129c2568731210e087c82b80350ad64b4c1608bbe84ff0ebc010827f0d0210061f7840307f2437a010c27f00421a041d7840103c70f841f68f208043078c2a483dd00420f841fb92d91e51078e1f481e3094e283a0f1ca090a8215241ee802107c20fdc79485e11e5e0ebc1d981e308ea13243a3849483c715042a483dd00420f841fb8f290bc21794231940b1e2227344f381fd0e5a0f841fb8f29075e0c543a38f310d120b9c0f18f03043e3bca13ec3b317b100861ee85410a920ebc78e83ed1e42179413f822304fa3c0477983af1e1e0f742a085491e3a0fb479085e503fa1784396874725b23c94791802087d30ebca8b827f07d20f841f78dcd05fd100678e83f587ee3ca21f4c27f075e545c1f48dd105fd0fa613f83af2a2e4cac17f43df8bb210320c7c50d257d00660c783df00310bfe1d883b305fd0f7e1d783df07ea14ac45143df875e14ac23942ff8a4e148c2724019875e0bfc00c83df031e0fa41f9827f07fa08b486f43e984fe0ebc86e83f7045a43ca1efc18f04fe0ebc1f383e107da08b4873427f84fe0ebc1f4402185ce203a00cc18f07be006401085f687bf0bfc0c783af07be0fa61f48f1d07ce3c7a1f4c3f307c23c9a1efc2ff031e09fe1fc827e877b0aa41b8928a85ff0bfc01343b78a0e447217fc2ff140210dc0c784f3076e223c259851f09fa11b450e43b7875e0fa21b6c1a70352207217fc18f095a009a0c7c3b705fe28041b68027031e) (q (ReplayFast.packedGroup 6 0x138400284d7099e38fc04b808300ba013c04885ab06860d4406786e3092a359465894c10e95033e00c808f012a1374270800509ae133c71f80970106017404881ad0eb21d5c72885a70aae15641e94097800a120424384891ca209c471140958032020c047805d009e02440d680050eb21d5c1a184d70eaa0d4426e8561012a15fc96d855705aa161c2d385bb092a22a48d8809716ee32ec65881bd03da00fc64b86f51c41025e00c80830ac2023c02e80910eae1d640d6804f012a15fc2ab92db0b4e025c067848707a5033e73882bf1c29025e1438e82812b00640418561011e01740278091035a07542d580050eb21d5c1a184d70eaa0d4426e82d7012a15ec2ab85870b4e16ec24a874b114e35945cd8d71196e463c28281ed01a61dbc6768487070e0bea04ac00506a20d0c16b80830ac2023c02e80910b56025473d8ea51d8e163490682c11152229c65b91b1231e1d2c0de876f000238c41ec848104e102560418561011e0174048809501a6168c2c6920d114e22bc8c783110ede025c0b88e26812f0b048a68e3502e6378204ac00506a20d0c16b80830ac2023c02e80910b562ddc65b874b0dc602540dc8bdb23620a5445487d5241a29a475340958eaa024465d87531972181c65a879919663284280838127ae4aaa027c091011e020c04a856100ba013c7378e87041a163490688a9114e22bc8d8918f0622409c3b7914d1c2638a40b98dce809f01742b087530eaa013c738858d012e083c6e592951cfa033c2da865b0b7d033e2c688a9114e461c8c788850ede38440b98e26812f16342b082f9241a3fec6e588a71c2205cc8c7825e80bb1d5c26b875509ba1cb488d9510809f15843ab84d70eaa137439f820d00ba013c0dd82f91d52025c06741bb8ac2374c90688a9012f461c82f404f841a025c02740cf91524c7c75587432235013e8cb804e812f08348cb873f0ac24834454918702ee4fac1dd8de4812b001427084d7099e137471d8e3d1c7e1cfc2c6857d0006025c04a8dc2812f084417c40958abe00149f592951bce393432d82088123020ca878083011e5454048869d012e001420183ed07fa39046e98e9d041a4ccc75286751d4e162467888a9236206ec9f58dec81235454201809507da0ff4067809129fe543a067c3ed00321d643ab950f1d523a9c2bf91cc81231cfc1f680050b12543c7548e4125b6083470a8cf10f52409a047c083011e0244201809587da374a048c0830b560014047822f012a2e42047c0830ea60204048808f052a033c0df80d7159a35649df8bfa837f06fc04840cf8d0e033a0dfc4d70d0e19cca5a408f81221a1c0418095000a0d0c26b834b06a2023ca89804b160e05d40bb830903360b54a8a819f0f32073c2d18522811f020c048809506960d440df8799173605d4a888309011d06fe04a800506860d440ba81770e5206fc16a87430b462dda04ac0050652025471d4329800a08341038e38811f135c3aa84dd011d06fe3aa8b9f06960d441848b8309ae137424c951917290246041809102ea06fa0e7c757099e1d4c26e86d90c3e15fc23b41c38e86187c9028476837f06fc04a81c31caa389439f81cf02ee383a0e7c7530eaa409c15f88090c6a1e7419487430a65070e1a881bf012a00143ab83430ea6163c0e18e2702ee0b5470881cf0afe1b643a1904b1d05073e708800506a20d0c16a84cf0ea6137473784770a4e3fea0e1c1c3039e05dc70541cf8e7e1d4c3aa9027057e202431a879d06521d0c1738e3683871cfc2b0806b11d2543c02592db0a8106fe002834306a238ec71c873f040e06fc16a92db02e638f4711855f07ee070a0dfc0051c7238ec0df81751c4506fe2c78207000a1d5c3a982e500d625cc71e92db0afe383436c90650e86122c72840918106001427084d7099e13741f580911c7638e439f8207039e168c0b98e2300d606fc47441cf800a38ec71c82070e7e073c71182e52441073e0028e4f06a20d0c16b84e109ae133c26e817308f238342338caf037f0fb471f409182ea0242067d513009605dc2a0409186960d441848083012a0fac2d5875709ae133c3a9875509ba125c3ce872d0e961cac29d8091019e543a048d5010b76229c8a5918f037e024473883a71c5506fe0488e5a812b08341018e5481231dbc8ed8e24810702443418083045a17a43a4809502ee168a069cea9058239c204ac0910d06020c11685e90e92133c26e80950aea033e025927924c102560488683010608b42f487470e92025406784dd099e11d4002835106860b5c65e40cf86a20d2c185800506860b5c24880d308c639fc73480cf1da5034e1a8834b061639bc72b80cf1d310256002835106860b5c11683550696133c3a984dd0b424fac99f80d30bca099c186857502e611d42d180951d2632f42318ec6812b331c5ee86071985020e0488683000a0d0c267875306a213740418dcb1b8602542f494eb0e92378c16b8de10582073c2d080d30bca37742ba84751b9e118c0df8cd0839f378c0028dc31b960d2c1a88dc70616033e0ff9316812b372c34180050eae0d0c1a5875306a2088c04a8de10b4a4b6416a859f25b60c2ca8b81ce812b00646e380051b86372c3ac875706860d2c1a8869d0e7a0b0416b80951bc61d1c2cf8cb71386155c2ba9516812b006437182e7061626cc24f8c9e8107) (ReplayFast.packedGroup 6 0x1f661b886b88faf06b44c88985130e257415593db026e24fc1bf850726de1fb2286c4f30fae14344e089d5126e4f6c894837f12a11436279925d11120dfc28647d792f2222448947cb836206ac8e5460b8f1e0f8a248c69d1092124416d43e387c6289a26bc4f314a6497430586b887c70f8c26b814703561c3e329869d29a20b6a329c4f3123d135e0d5814725da0d840d681b1147e296451b8505070213c40ce895709ae194c387833b06e20c244cc813703221ffc3f992f912751c3e0a38361036206ac16a8119030a30943f8465394b228fc9c389d88c170dc44cd44d78a0a06b40d881ab0dc61bd44ec830f061604dc19d819105aa1ffc08c860a87c7152c2aa87210fb2194c1c084d714761414387850514aa13cc487838106c206840ce895526264e040e593c5093e05ac42381370282158c3fe91330f96064c75192df138602a437986ef0bda0f8a387ca55035a06c4187830b026e0cec1c886ff12aa270ca00819089af194c1c085550a961c840d681b109ae0c8c187830b026e0cec1c886ff128226ec8bf913527e5135e32983810e1e135c51f470f8ca60e041b081ab09e61c3c9e2849f0d3a1a9c08c82db13751c3e1c084d68dbf1a740d5819d129a4b8438746538aaa152c3908a5914ae194c52b81ad036206ac191830b0dbe271a329c4f3035e06ac3f0899b0ca61fcc4788dc5267a221c05e85fd0fae271a329c36110924c4c32947e189e60f4c49e47d986c206c40d587d914b2277452b87e106f6110c9e288490d3a1a9c3f989c7274e046416e8371133647f449e47d98702201c015884722661f648bf8a04900f201c52a8a3b13ae1bd49774807863a27644e786e925dd1f864ee831d14ad1f6651d8e9113ad1f5e1b882668fab0d8c93487608f9706b40d881ab273a1b7e19d86de87f70d8c19183fb110d1eee3e1949c8e6b05ec39a47a986fe0dec4a1479ba74e1dce08c930684eb1d3c119862f04e91dbe06281828e7713ac70147358eaa0e648b4473187461cae42487f31f111ca63f893ca8e1f255435389408d231a444db46ff836206ac36fc2d502624e5a35cc1b103561ade9bb82d68d471de432c851e8d231a9c50c468193b2181c4ea467b8cf629544e286ab146d19ee33d89b90d4a270a33dc6a70d5e28ca33cc1ad0356000c7aa8f5d1e923d0c15f94e28cdf3f342318fc6828f1e540a38119033a19bc4db4675862a0e8a337c9e10f1e0d7431083a110921fcc9d38a1e828f1e540a38a1e8a1b06744884147936e18ec4f0836906fe051c3c783a1108e1ff49a28a26828f035c3c7837f06d20e844238849144e23c43f987fd27e604dc89992df0c4a14340d5852b11863b0c1b49159028e05e2336c37b06fa267a329c19d12b518ee0ce89468c6b2124015462186fe0e044ad461b862e0c844e4460fa59e2722306c16111c117de42487ec8bcb1b1489f45bf8a2651522ddc54b035a15540d88309061e0e4c39045b7857e20e481345a5928203744ce45a38e8e178a2cac97d12c21a9c4c0458986760c222bec6410f0915b636992028acb079c5d94561a9ee29d2046c5630119157e0f18f1c831f063c37892ec8aaf04c498345418e9a13bc420453386fe4d5494c452986fe0d8489745279a2210bc09b86252425148e2b9918889c31c64389805c89af45fc267d12d0055095606282551f1112e61b19252893f0d84306802a89230464a6744318fe623c49d391610ec10fc6325864500b90fae2cf869700b90f6e04f809b00590f5e9168bd887a74c9497c40078ada119400343bb8d22203436f435186c61dfa1a5d3a71c323712194c50b22b907ee28b841b0c8a10c2095c72703f61c8200cc01902550c4600c8f1485f700649d242f98032165214dc01929290a1e00c948a8503006435c427180324f4a0b1c01902c5097e00c89aa84230064a26420f8032470a0b4c01902d1082600c929083e70064a0141ed80324eba0e8c0192455073e00c863a837f00649cd40f3803203ca0dec019119906ee00c8b4283730064497416580324a22071c0190c1d034e00c91dc819f0064387409580320592048c0192321023e00c9184810700648f0407d80323f8202ec0190aad00b600c802c801b003435a404f8092074201ec04b0791008e041808f00ba0254027808f010616ac011803d0e9607f427084d700fa038c33a842c80fb07f427084d7086a0a0403d403d803207f4002875906aa13843ab83570686135c2bf91cd086a10ac01e80d504ce1a1c14d4023809e00143ab83430ea60d44011857f25b60b5436c40238032013c048800506a20d0c16b8cb70b46015404781ad0046033c03e9140819f0244002835106860b5c65b87551ae2025426b834b09ba033c24c830d1aca33b437a83171d05033e26b8755011e1d5c26e911a804700640278091000a0d441a182d7196e168c02a81190ea635bc3aa8d71011e06b426b834b09ba008c0b8939b168e033c0868ec30fe24e9a067c34b0122135c3aa8d7106a2137424c830d1aca4e1c67640979b3e0c340f940958032013c048808f035a020c2d580050eb213843ab84d7099e137402e80951c7e163404b80cf056e034c2d38557113e15642d1920d114e463c3b793271c4605cc6e140d389ba138400284d7099e38fc04b87570ea612546b2874b0afe1b7c2308f7b0971033e047809509ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a00fc017003e018615589e0803f051c0d0801f0492005c2a8854b0a8615540cf873506b60dc44db82d5148a24cc4d48a4d13d6274c97987a511321d3427982a5062a12e47018847109220f40b585ff0c061a7435087f301864e9c08c811b00c10b5600f819f0e6a005c1b889b706b606840a382490f4a27843368a1f151a047c08d81190742212442384ed0e9a207c70182bd0d3a1ab435082c3107a05ac2f88060828f1b7c0ce8147003e005c0d681b106220e4c184830b05561c740b8891b13e226844f7894513d20b549af916d13690c460d080170556016a0a3c1a1002e1e3c0ce814700b506860d08755003e0a5400b854b0a8615540d885951342259c2cc817b07320c4426b89c903ae1e3430d89b513e2150c0d6855513de1b64353908289af135c2ccc1a10f22067a2cac1a1003e0a5400b82ab033e1cd41b88a1f09e626dc3c6859506420e8c42488f10d2245420d0ca2713c2005c50f80170556527442488f10fe6211c8998363003e183c3a7865504924e9c8a8933d02321a742b187cb136e1a8415e883d0be2182445981a114162434a4f87d90b22451200fc9e1003e005c1558599126626a49b18992803f147400f8924902344cc3fe850910220642429c43f29d920ee152881c8b2b257c2ca948c9073400c9c2481f89d612e2409c7fd22664fcc408d25f1d45203e2859246802f005c492480b872a18ea183c79916210c0e22a8511060d039603b80490b02039217ec30305fa0d62404c06501524a0a403c76706811fd615792ea806b15ac01a914d0582082c96147e1916e234a0dbc109036d1f4e039822d1f010ac638282b1061900de01b83f90fa519c633887a08fb30e0428094448f53144c3d4470f86ba1c3a3ebc38312ed1f1e0bd921a83c70fbc0f1461b8c36258a3d4c16128911e6e002892087d706c41f545e589f217922bec3970af90cde27a905080f30dcc03c404f8aee013a0eec1a503b90cce19983368e63169c99b40d3871e034a387c31526011bfe1b39158841f0e3c107469ba33e52b217dc1cf05f50cbe1ae930284230e4c10842b9865e0ae2342c2b10d3519ee22a94728cf3116423b463b8ea6516a305c39706b116ee8a492e686270d841bf850308960e8407d9138819713b4951405b8c1618ec4d0401f8d0a282a00bc3130ea6005c1ba801f267245a200fc379003e005c1ba81af03561c3c1ca839100b6032c2dd93f904ce17f45098a27134a140446440cb802e0dd40d781ab0c2a4fe4133405b8626274c00f8a4f008226f415289eb06ba26a418a839b108e0944375867b149100961ae83b2803f005c1ba87350e1d005e00b80250196007a014c4f102460c8c24f401f8e1e1bfc9fd83990052007c02d81ad035e523c33c87310206035c3c493a105391cc62dd843b0bba27da387c313033d1bfe014801f0ea605ec3428293072a16ec8b4835b13c2289c27692e88d0b263c4f089a509da44aa014c01f06261d4c14b819f02f60e548b48373131e25b44f089b706421cc200fc313002e007c014802527a1016e02d808106264fec33c8107141610ec05189f68cf34fec18987dd0fe6282c4c784ed2979016e9fd896d02ee1bfc0ba81ad003e06c40d582a1052e480430d8f531e9a080c7af86851f0219e47ad805b1eb1186e30d89b5063626ca37fc1b1035646a236fc1ad0362391231dc3891289183e1c0837d13610c4e0ce852b0f161e5c3ca863b13de27cc4a2838d0c160c4c7519071120a035c40193f3026e1b7c293860e8dbf06b40d89200862706b40d886e30dd61ba44e4831313d118ee3cb819d0f16188431d895114a60d8428485330dbe26b231dc78b0dfe289c31d937f13491bfe3c58a270f16067431086df8f2a0d841d0884722661b7c3718a19226606b40d7917f0dfe1c3ca0e838f13951c3e0d681b1129e250c189c161071e0c4a37fc6eb0dbf3a8c4a346b99396289c4a39387140919ee3ca8a0a8c17268448d89ed128a4c744f945bb887e284a2ccc2ab1499124635686a10a710b560d881ab06e20b52135c31b073d01861b188f10fe6456447d8491015606840d585991fea05d40cb8ef11efa018407c826b12121f1a2ccc1ab0e5a166482a874720924acc82683ed1f09166603581a10b320bbc48592b68b4b1c24286c15b0935135e0d681b11bad12460d681ab206a1fd484143e38d3a1dca155c14707c60aac0d8819d143e124431090d50f51124627985430aaa1b641b083a11c06212433d87f30f350f8e50f81ad0556051c37f833b292206743d481ab076f13cc1b083a10922380a0a3c19d035a0aac0a3860d03564bb43d487990f1e0f8c1b883b7146e266449d84f122510f8e3d48361036206ac16a86b9023229644ab8a3713b213c424f8e7903090ede0d5870f09ad0aae3058a1f07c61e4415583b70a1a16941bf91e50c0e067449f45a589e649744c7450d876e0aac279899507a624da1dbc2ab09e60d840d781ab076e4f140b581cb017a17f413383710d210ede1558a1909e60d841bf83a3109223c481886df0ec10aae1558a3b14a214344cb87d91386490418a87ff13ae06742dd8955026e0eda286c88912710aae18e83270646143441d850d035a16944c18991130a261c1be8899055606744238137127e1ff492245a586c21f644dd8917033a169447189408a1b14343eb828f12c2) (ReplayFast.packedGroup 6 0x732043c59f03fe021c2318fb91fc6013c21482e704ba49fc185408783fe01bc2cf81e1009e07ac7e1407580ea002e3378fcf00163f1a03ac06f00ea118c0438fdf1dbe495c92c904e810f01bc10281eb1dcd01d677082051fa100d601d80570e920fc42e3872d08ce00d404381ff040a01d416181d308f632bc16d8d1902e60c6c18541e185b6171c2e485a10b3a10a4024825904ba2c1c93f82d906160d140eb828d18c5074e2e384330b3e1bc477e408780ae00d4037872d08ce167c04393110b3e171c21983f10de2153a043c06f08ce4c4441b90b0806b119c02b859f0b421cb401a9085010e002c83c40878b42167c842848708ce1ecc2ce85a12102161c99392371dfe1f4c7c5403580ae1cb4233803b07e217242e08075058600d4134829e806b1d242e3859f0b421674043831b061646fc0b982db006a32bc61b847b071e1f4c14641738b8e17240b9825d24fe019c23d8cae82e717242e085450a76151c77485430531021e043847b1a31021e98c8ca0810b0aa4893407588ce0b0c0a74043810e495a005c569001500ee02b83a90e920fc42e3859f0b42167429d85870e5a05dc01d808500ea00d402190831dfe40d424382e880870bbc0b98eef1e160b0424386890ad6010c37e8f0111b6015446881e10d6901d62ce85a10b3e171c1f8874900ae05dc01d8085004617242e0853b266201d49398353059a0b4412c830b053e09a41ea82ef1e1a39ac7ab835903a60a147c743d584d2394c7a98359050a3e2c0e98efe85df0c6c0b8849b090e346a042d081214a428c0428f0900c607ac2308463222a422201dc17700ae1d241f885870e5a0bbc0ff820500760b9c185835300de0f6c77d43538b9217042a2853b0a8e01d416680d3053d00ee1f882ef040a07fc2e38177004617242e0859f0b3a14ec77e8f3d06a601d4939803b059a0a7c32c87c7236a3cda177c5c702ee015c011874907e217242e0859f0b3a14ec2c3872d07aa4cc403a9273059a0b4412c82ef1d02436478d8f6106b20a7c134828503a63e5a177c05700de1d242ce85870e5a495c243886710d6220c40a82ef0dfa1bec0f286890c5e435a177c0570e5a161c2ce859f0b92171c1f8874902ee0f5403a806f05de05c4098931120324454231900e87ab01bc1d4854f24ae121c43188671106152c82986890b2e05c41ea454f9e36080482a454b834a080478b8f190d1215ac2a786f887ab49b41008f1b05de3baa174c6892416068c2b581cd90c6219c44d888303990786230846324c23c020b9c06304164c44821846108c640dc02a9260806b3c348229085006a429a042d0811e12082c820407580a6503202bc07500ae05c4174407582e60fc403a80570b8e008c2e4859d07aa0814100904906a6014c85b940d23aa196416690b3010a14ac3e3819e82e716841f8807500ae171c01185c90b3e16747968dd11e223c0c79881ff05ce3bd4185835300a63caca0691d50cb2215c0428f2680af01d43a483f10b8e167c2d0872d00ae41ec7819095212e3f2410581e120721bc4843405787e201d42cf85c702e61d242e485c10e5a0a7c90b80571e2242ec85e82010d12412437890bb1fa6119c23d90a91ac234642b486b10cc213841d140578e92167c2d0859d0e5a07fc1028f2f1e623b8c77a82e703c20c2c78e91bf02a60e3c02b80f30519150e15480d287ab42e41028f2c82e705e403ac74907e2171c2e485c10b3e16842ce872d00ea05dc1ea804f086605ca1eac2db05f310a412c837105b20d141ea828d053d05ce0b981ff20c641847dd81e120ad05ce85d90bd1fa6412417c90a880eb1cb42d0859f0b921d2483d9095212e0ba40b980751f9207847c0908685d3167c2d0909720f6401c18782e9061513864278845108e44cc1c0850109d61a8c40f44d789da0d8c97443f18b92171c5c843db890e438492b4311887e0cc2185c5c719cd0bee808848720350be616293b885ab167c3a385e0802f005c1ed42ab802e0fc214dc01709c1006600b8018850f005c17d4281802e0be2138c0172579097e00b829a84ab005c1434211802e0a02107c01704e1058e00b81628413005c12f41f3802e08420f6c0170e61074600b820e82d3005c0b441cf802e08220dfc01703e506f600b81ec8377005c0e841b7802e073a0d8c017037d03ce00b80f2835f005c0de41ad802e06ea0b2c01702c9038e00b80e281a7005c06940cf802e033a04ac0170129024600b8090811f005c04741ab802e227a03ec01700f9017600b805c805b005c01641a188ce00fc0db405b86ba4ba200fc4f30971005e4f081a1003e016c00b83630c8606ac31083a1108e06b40d78947144e50741c789cb2266190c0d58fab14320c1c35c41ab835a06bc1ca939e8343016c00f87910341005e00b8a1e80b7005c02d8a1e8343067c07a81ad035e0e5c9d0405b802e016c0d0851d0f4106860d0805b0a3a007c00b89ed123606ac147898910a613fc72f89e8835706ac00f88c5054106ae211805a83430d8c02d851d003e005c0d881ab033e068415092b10f421cd41bb83b7066a0dec48c89870d0209520d0c01700b614743d0801f00b6051e28e8061918a067a02dc01f002e152c2a185550362016c3d09339126601043aa83970372067c462837680b7005c030401f802e068400f87a1002e068400f82ab033a)) (q (ReplayFast.packedGroup 6 0xd8c2cc83a1108e21246c28c6b140615a45a787fd0fe623c4279827d06e203740c69475030a37243b08109017e030c6ba869d024a531c3f18cf5027e1a02087cd81033e34940878add0b161724148856b26ae1ad22e4c58b1a4a2b741b184eb0b91162e692810f15ba162c148856b06f64d5c67a458b95ba162c303c6db1b06181c6de458b918a043a158c1591c5e1c2c978410f9b0234941588add021e15ac1c0837d190604043c68662821f09242c5810f0f1a15a22c5c2490202043e2758363021e162a337c66f25010ac66928add056215ac1be8c7f11122f322b5c363074215ac42442b1833e0ac43d24663987609f46404569997e09f46c242b19a4a2b7427583630ad20ac41cc85c88563349456e84eb06c60ac42e4c4c30b174ba46c442b195ba1db43968363098631ac44c837d108e2124426873b103e2a345018d83197e20cc3f992410f7e1a742b185ff023e0af408d86a11b8a02fc2c582f319ea0564717870b05621be43a542f383ba0bca2c5c5c90c5a162c33145698e6231fc1d48c830ad20dec1ef8c4a8ad30d8c39d881f151a0e8434e85fd023215a4424473186c622641be88490e76207c546869d0bfa04642b4466d905619b237ec1090df7186c336456b8fe615aa046c37102f60aa40ac8391287646ac12f808c8df31d1c2ea82ab25410f7e0ac83de8dbf36246c286eb19e91b6e0628c068c0f181c60346d989de518a35ac38106f63432321c6b511aa190a35cc38106fe2d8a337c8b70cdd06960d2880889230694248434b834a0d2a35bc1a50f591ac60d2940e83bb06940ee46a3834a1eba007c1a5001d1a460d287b88d0306943d3466f834a21ba336c1a510e519860d2889a8a73069429c4643834a21c2310c1a52289186e0d287b48c1f06943d545c9834a1b6a2dfc23d02c5165e2cb83c108f516661bf837d1631165e23d8479077e115c22c81b7035e10ba087c1a509d631ac6c48a0306fa2264280891f103e211c2b191330ef21ddc3198631021e1a248984595a5d236ca2c3c88f112e4904a3c457d854a42822b5d1fd180d04ae972812a898710fc6c14411a5021f8435a431386261042164c4c3107a4c5416445698fe6371405e92d1053d15561b881c105521ada2a8c381225e443a2a7c37d1f41152e2768fa086a321241a840df80ca037c293c7f30a4d151e42388ef073e1cf4a434527834a0dbc27993a7030e042401c926e89c320f41518c1c85db0e343a787fd22660bb441e43ad85523bb21d4c4e129390d4e19d8c1c834b06941a983a90952281a0d2c1a507560d4c1d484af13fd0ea61d48a1a875711541d743a98a4e28a40d285a506a6281c25089ff07521e1c51043a987521d341a984ed075a0eac50384ff10da223428f878d142a10fc49343a9875206922a2c5750555150e2bf83c6834b06940cf42f7a5be4d149f98ea30c4a035c09b86e305ed149e4f18353075a0eac97f84cf909211a2231c45528cd10a60db81ba87e3133c95543e386c24e0a1edc2a5063251c21eac6170ed50ea60ad85be86a7069450643498e5e1d8219ac50527c50c2e04e9411013200b2173d3d505ce211a17cc4390a3d0bde12b918281cf1de43bb86250dc6039a177c57d0f490ba61cc8fe485cf20440f382a0859b075c17b41a5834a278a14cc8f10fe64e9c1f1915083d7142c91e41a5833a25240d283ad075628840f582990f1628a43a78843109e1fb214cc5090f1628a20f5c36106fe12fc27889ff0742211c3fe9133032204dc3c58a2903d60a162458ea2834b25242798285034a28a2142c37f06c61d341d683ab0f1e286c3f68e03108e212434e86a510da1fcc4ff8507030a1dcc503427da2ce0c8c986426985523e5212ed4730512344422d845d0cd64dcc0db83c3035d0966283827c844b149c06b819320e2200c3718905275a111407341eb9452281c40792aa83cb0d8c98941e18d4a380a0e9c7fd039b211c3f641ad8e3a126a0d2c5090e9a0eb41d587bb098d05ce06b8526829f1454881408b8a2e022a046c2a9279a033c9494087835a066a03ad4851b1d018e6d58dbb11f6335a02bc4f70ed5010e6658cd31b4e1abc6dc403b87020d8c275839f0e6e1cf4801949e806b0cd4125903c8017122c2439010800f00ec02b83a90e920fc42e3859f0b4216742c3872d0016010c01a908321b601bc243925710c6219c8c3888300c6414c003854b086642ba031c06f262211842329115215d00d6005803b0e920fc42e385c90b82167c2d0859d006a429c0ff820520ee3cfc17c804e806b0fc43a4803b0016010c02b85c70b3e16842ce85870e5a121c031803505b6410c10582bf1e164e8c6584035890e010c2e385a10e5a00d418b814f08c2119488a908a806b17242d08587061608948458067006a3b22031c48700de07fc17391d303d60894433886b08c2220c40a86fb03ca18bc83a911521e1010e2cf85a11fba3f347f881ff040a0b9c7e08ee50616013c214803584ba49fa005c03b00ae0fc42e385c90b3e16842c3872d006a002c21980431f8a3f7c76f806f04023edc0338349222a0adc7ec84610119010e0218fcf040a3b9a021c0431dba018c1058fb525c607aa021c06f090e1a241738042801700d401d805707521d241f8859f0b4216742c3872d08f601d400581a500de021c7ef8fdb1fa2121c34492570ad2) (ReplayFast.packedGroup 6 0xfc436391eb02b64dc41f4834503610fc62d283f08b07521c6ce43f1908e44cc0a5815b07e24f94a4f43f198ea1cc46ce43af820201ee22384d902b60a541d78d110512126c03d845b033252444654365832e097c0bc430781ce44b444c41d78e3a0c3a0dac455260906ae11d880a829714740cf83ab0a3a067c0d581b503ae052c56741d78356075c0a5c15b0295075e0da8d210356075c3c481b509da4d0c1b292a31ab5099635c87e31041075e28e819f0a3a06d43cf81ab0c7e056c3438288836b108c0d5858310a6115498283070f261e3437086e3052a20dc0da8a9b15962a145568a670a020994152831721dd06d60da81d70a020fc20ebcaab152e2afc0eb8a70906f13b442a86b11a5e140441b485589da215428092ab120a241c42287c31042147a42accc918ea33fc5d681d783ae1c3a429c4470bb202541e0840c8b0714742c1819e842f14441488673042d20de28f82651c111eb689792aa8b0706ac0ad814b0f5a1a1c0d5879302b6052c14884ed0b06214c3588c57071620dc7bc48538fc6056c14884ed1042493441bc6250511208628e8075113251f23f1c50109da147442788450a3e01d421d836f29d2353a2c1c1ab0f26056c0a5878d0fc6160a04ac4470a22052c04a80eb29011e06025923a883b13e420d841d00fa024423c470d95d21722361c51d0756067a264d1c515de2a9c47d8b00895b10e436184ad15e62bb42648a8a8d872a1c56c84c915a512ce04e91ac86cb10ec69084b3095a333c02d8dae835714740d5816124d621f424d41ab8a22147438687a30f4a0dd436194730936132c26d84df08b6117438c878128de1df421a91ab0b9218ec14d876b016a15cc0d583648e1b1474361849b0e1a1c243d046c38a3a45521eac3750d860f5240bc1610359204624d880f8efa0a22404c1fd053d09fe18a827e8fc712b46bf470d86ea1444a3094730936132c3a1870d0b921daa3f0c35d0a9d1f4e20a87cb881e15d41e7460b8eaa08ec30547c786fe4bea2a2d38d081e151420a41b58f8e06d453147c786420c6c54c42818b924d4c14047bb9ede3cdc07c8fa886cb0a2424b844d08ba0d9210bc447042d112e2258b5a8f73317c2578c588f6b10fc6c945dd8bba028c20a47b38f6632ac6a686af1a6d1ece9088cad0d4a32923d7c43f1a511eb656d84ad159905ce0b990708f57132c90a47a78bf601723b9c34d23811cd63a182d88e6700149b4472b870209961c582648cff19fc22646fd835e1b7e22e94728d7310ec6ad46b78b8e174c02e46b58e1a126a043c395010d1ace22d84988d6310ec68b4473a8e6134c239922c8d2b12bc6cd45a989a651ca2cbc161243905560af81548b2b10fc66144c3855e18ea071c0e3050e1734a55444b8d5e1a94594415582aa00b21b2c0170825085e907815f0511085622380e6836b0c54532414b888e0972081c1090296047c3034061821e01843cb8d83021e0184081878b1a4a2b741b28d8506c236241c083a1109a205c42487f3108e44cc3fe8a03033a2d3c9a293f31d464b7c06b80db01b204dc37186df0dca1b9c3128627243a504c8b58cbf1746075419185b1042e085407c81b503061ac429c4365821e1e5403041039b062b7408780610f160674081406180c2360209fc4af182501866928add06ca0e0403084ed2252301a030c0611a4a0d940878add052213b43c98d85027e0e0428092a3086e10ec6a8836129420e8408c88471092213425791330fe6205c6ba949f0ef2061c27c85970dc61cdc399862501fe1af436782870b8616a414a81d5042e2e8a1b2c06106ca043a09fcb4f027e31aa1b2c7891b1101860308d80849f20841ae837d0466093c1b2406195ba01842258d3f098613b41b085948897018456e8d25087e13b49518d88820736245a7937f18d5018656e844b00c234fc2768103118a307c894837b01ea50ec685410386262d7a030cadd1a4a01841898b4f09da0d8421f86db28ea1fdc3f987df1092040c1d080d706f60ce40ac8cf480c30184225cadd0986360c692844b15ba13b4603912b18d5112e6928add021e1acc22545998382487a225c59908962d3a2ccc37509da36145018c6b06c20df454683a11092213442587f30f7e1ef4a3a80bf018612cc25785991aa235d434a84f9197e0c8c08d86b90d6e308c06b943b06721ad467a46b780121ada37cc0d728751ae62d8911728321d0235ac137065d1ace3c3810e8d2b13e40988db727e21b4c30b847b08f20f0422b81af0556134a331c14b0c0f0b7c007445f8e02073a089c6950226117a2e4c6170c2201722ccc6e30e664a1c95044438d66110a2c5c5291d4515ae2b1866e8ad30e0439593d48a070d9c0c3413f8a060d84299410f9b0e043c09f85691a4a0d8c56e84f3033a1ae425c8e03074236245a78a030ac6211c42485090a521ff43f98ea30ef2064c0c88dc5274e1a242c885ed01b6036406186fc8ad32b743c7819d1a4a13cc3c883970a1e1d545a7860706fe15ac70186510d3a15a49bc83710262531c266858b01e610d22c5c4f319ea181c1bd856b1c0612e409785690d3a17f4448847a827f043c56e813f1a4a1e442c5456b89e6380c6c286a51ae904fe09f856b021e2b742c5cd8918d60f340ce8b4e8ad704fc0878add1a8634fc62d937f033a2cf209fc10f1a4a2b743c7819d0c0e))) (q (q (ReplayFast.packedGroup 6 0x1fcc2768348842b085431183e510921fcc7c48bdc842b08543c6836107ca21243f98f89185a13ac1e142158a3a1e8410a836107ca21243f98f891821085610a810f06c20f94423884922661fcc748949f0dc6109467e91fd17d10856280837d0a2a056c1b083e5108e212489987f3293e1b8c91e84ed1f4210ec10a8d4f1d0a2fea1adc43f0a0213f4464855109d217f41ad835f1f3a2f7a43bc78d192519be2f6866e90eb054ca1940df86fe226442388490ffa064c06f819090e70dfc439485381ae0cca0dec875037a214a43ac3f307fa0ffc79047239e660fb47934097812e0c2235ec4f90d7a1c8a2c4c33d0b1104a615781292301203e2588d1c83df07bc47f46058c0a1bea127c7f3297a060c260824e8fd31fa4a2f425389f21dac407823f847e094a178c39328a5049e093812d005907761b7874d054a046c35082c30d5a2074178823703b921ce279925c90e3462c016486f91ce4f2a435c2db0ece487a432c31d07c506a62458740834f069c0d4883c90731a9c1b4883890c3071c01647e38a121d3c3f18ec28faf1f5c423826b86fa09aa218c36f0861198e9be866290bf13cc894485b9c9605b4a1741498c0e05220b2c1650f09198e9f993451d46042407086eb0cc5215e222840e90ab14ac85f44438dd6110a30bc3750c2e15cc3b54853a1ce0fe479944c384760e3c261455f8802157a41dc36910750d2e084834a906f1a9c19193fc8e131c2409b849a904304dc0f54811956210fc67c480f8d7a1b3c0f9463b95c635ec7428c0c8693303c97c8ae485a30dc40bd8391055249fc9fa82d72356416c16880cf0691083e30b87670c22083c57481f28b7f09043da416385520e440bd863b047a0dc48d581628a8f0d3419f82d8869316fc7bf41638d8e416c9fa80cf02c64a4a176cd410dd2339201ac38128d20d8c2d982ed006a4cf201dc363070200ec2a38849226623c41a4949e90170e041bd8cfe8ff30e041bf8b588feb0dec1bf8b308fcb046490c43c395c24be460542f78fe60bda050c3c30142175c20947e3889e21b23dac38f239d1dce3fc92f883df0e2c3a781ee87770eec3a5453ba2661ff42888c6527e63a8c26d8eb880ab015429d47338f6a2b8a1f1c38507c50b461688732843b0dc43b940e5843a03922dbc73f0b6d0c1e1bf83068e8b01ec03045238e8a148a2b2c38f0ac90eee2bf83ba8f4f0dfc9c045b7841a16da02fc20d00bd14c639e85308f3f035c4618ec28e470dd430a876a8da30df41bf8b168d870df41c0837f16391ae61be8381152d107e1be838118e90bde47f87ff05ed0b7616e85fd23ad091620f82448d370d9c31145d993fa061a04ac5d9012a36c234ac1710cf50f3e02583ce8d0b057ca39456d8ada126a289c5130bc518f62e8805c8c27036c06c861a8bd70b04a6a45c18d562d722cec75309f246da0fac81703e9144e2cf849a8427144c1094583882a103c2ba91a68a7f14fc2f5456d88b61c8a05dc23d017514ee91d92db0ed5011e025804708ed082e22d820a8a1b175c1e7416782ce1fd2105c7170d09070e0e184788403000c1058f13040241f2105c20b1e0913462ce938c84bb137c12e44ad809652da1f4c53b0fc90c0e8f8849a84bb116ca2391ab00b9085e21f8c6e837b100c1fb8f1e829712bc69a40e3802e5262043c51502b6021a03dc07b0a3a2c4203dc1bd02961474080807b12d204c43cf938b269e0c0a03dc1bd0a3a052c08080e304ba067c03d8d2081c7038c10b9264875f13e42b64281881a012c20a41bd850214740a587a3033e0ba497b87a504be06f2140c51d07d21e8428e814b0d8e4dc40cf91eb02b606c41a29093053d09961bd837d1505085e2ec8265042d038e9a7851101c61ad431e815b02be1a1c907426582660256223886101290976361828104ba14740cf814b075e0992239c59f08290d961e3857f0d350a0612e851d02960d940cf815b28e61e943d192f70936132c22d94370e320a020dec15b23d606c40e39371032a1b440de8767269a0a6c950436584ba14740cf815b0f46203c286426584ba0994567425d82960d9428e819f02b60974223934f24ca1ad4071425d829614740cf836502b609721f8c6770b821e9a12ed34f0d6a0a1c07186cb04ba1a6a1b2c51d033e136428e814b07d2067c0ad91eb04ca13b41f8844d06ca11cc57343f184ca14740a583e9033e056c8f584ed095a34441b2c0eb002e0d921f4c5a5033d099628e8265033d0c0e181828684cb0eac28e8265033d0c1e1c0837b167109961f48291060e052c13284d11c96097c1f844d186c231541d04265860e09941f4814b108e212489987f3223e04641f884d10b06052c08c83f118aa10dc309850101cd184e0a5807b0d71160e1b084ed25d21a52268cd7b295235fa1f8c37105520e440b692eb297e06c2183c3e90202052a132c3e9029609a43c68c5502960d847cf879306c213b41838d6b0f2613b41b887f311e251d488f80bd02320fc421b82650bb236c4206853700960f3c36584d10c250fc628f850108ce160a183cd7f0a02147c6348d7d086e0c1a1f4c4d907d20fc4398c51d0f450fc60a593c107d20d841f883a106f60df462484af18a10fc642487f3223e046442687df05d2035c0cb83f1086e20421f8d11102090fa60a582690b4a31541b083a1029621243f9911f0232) (ReplayFast.packedGroup 6 0x34bc27684fd1a9612a43a2821484d30a5c563826902b62b1c257867b15850a5e697829705a31d142548d2a852f0e2c14b806105a21b8c21282ec85a314043bb88ff09521fcc7c48bf6852f0e2c8f5815b052e0b441c8943b0362097c04e949885a30b4421b835b19ba19ec69b8bf109aa4f0c7c4435b88c2177469042d18a0213b419894a317ee1bac5f34217801a085c69782d100f601840468ac1071613b427e8ce30dea1ebca5142d1958208561c5850109da13f45fa82331f120cc410a87f1086e338c8998e9101ce018210bc00d1a5e003410b807b05a20182186c4a115850b461358371026236dc366946b27164dc40c78345055a111c214426b8942348a10bc00d158204cc5f7821701460a5a10bc5010d620cc210ac38b055250ec2128dd701ae1b8c0ea8777228609ca034c31d193100360348c3900d22a24034800d042a1d142548c70842b085c5e4856918e901a610a8069153d08560068069198a058c1684069842a01a40068ae3095212bc03083af15b5085610a8069001a09ac1be874509521d1427f8733061909ae3a28969095212846bd421580d2003410a826b09da44ac2578c0484d709ac10ac51906c20f9442487f30c7613b41b0837d075e1b4c09893f100c213fc1d98fa1042a10dc33494ba84d70ebc134c4a900c108568958c2a80d30034034821504cb1d142548ae2842b2b94276837d103e085401d8ae70202158210ac363074221243f984ed074a51d20b1c4a90e8901a600680690e8a058c1be84eb09fe0d8c1d9824906e20f0a0b1c4a91b3101a61be8361001a058c2758069021e13fc25483b322560d7c6188101185501a61be816309d60d841d088490fe6211c899815b00d20eac10a81e1042e47f460d4215842e36bc7428c3080d30df4280877909ae1894034416386fa0d841d088490fe6058c08784a91f1230ba0b1c37d06c20e8442487f302b6058c10a821782020a720b1c37d06c20e844278845108e44cc28087790c4a13b428f8069886e0a22006c21715120034034821702c61d1427f836104ca2a942a88787155509963c9800c82c71e4c36381630f0e0d843a284ff04ca154457342658e8a2ae457f8e91120e12843e18aed04d604c41458a6e842f01a43a2800d04ca30e427f879302c61e1c10b84ed18aa159c62a8c4f04d2323a132c74509fe0df42b382650f26330a132c7450f26058c3c38d9706c213b497483e5279e2042034c00d04ca01a4544837d06c20e8442391330a421e1c573406984ca0034034843f0f0e13b41b092e909da2f5c89486d50df23152034c37d00d20d6c27691290f0e2f92034c6c706e60df42b394a109fe046403082db05b247ac0ad834500d10996132800d0f262b82134c6f529450996006826504d230fc5e3856907bd09a613480610f262f447c487f3111e13fc27682170a3d0c361b0854a84d313b43c9878704d22f4462a912884cb099400642d189da44ac5ee426589da44ac3c98c0a80d305e402481b0801b003413280690e8a2a7c27f843f05a23104275836307523e8c220851f18860de41bd85fd111e30d43f9870b02b238bc186830f067a0d34a3a80bd0436099a034c00d04ca0edc5398aa9150201a48ab949a876f003413283b7188222245e343b7887e188c1be83e5108e44cc29083b709d63e8c92e80610b4a2f921dbc62307ca21243f98f8917c5099632a8411011a18043218265076d190e275874509fe195421f851f111e1fcc478911f148e521a300c4110e8a2b9404684ff05a2314c2c8c37b0acd0b4627f82d08acf13b41b083b28823195414e42d1887e0d84276854e842b30cc7c48b02801b003410a8c41187e0b441ef8bc70e8a1cb41afc38109d612841af42d1801a085462084eb187e2a0416883df8f1a310a168c3812251085610a808d07be2a4454a84ed04ca1e341688a9687bf085404683df0f1a31ba1efc51d0f423154639841118e9085610a8a91191a2f44275912907020dec64783df189d0856544878d042a31d41c084118a0213ac701881f293a135c34e8563108e10ec8998779293e17b437185910d1218dc45e88c11346198210acbd50ad221da006c00d0e8a085420844538e0a159a208ccc30e5a1e34124837d198e13ac250835f19910856006837d042a104457e83b7853e07041db4411842a00343c6841115ce13b41be82d18e8a380c97784a70d3a1b8c37a82d1117a2aba1afc36309fe0e84701881f06be211a208c74506fa2c0c1b08411225e527a208c6e30dea109455e4215801a0dc43a2807b049208543c68410842b0dc4124821508230f0c6ca435fa2660d7a10ac371049208541e1c89910921fcc275837d09fe0d8c2508e03103e158c42788470e9a52843bd94750546030c05f883d046e182445988b9105a1f9c421845302490d7e2b192ef0ef21bbc208421586e23674276821502621b340c78df328d6531c26688bd055a1b8c95a93ef29050856250836107ca211c899949f1d221b8c2128d06801b08541be800d15fa158440f434995e63a44559400d8f1a13b49f0837d0e5a0e84423884922661fcc1a48a7d122a29fc701881f294251d42808779293e158c01c84670c6618c4344800c86930df49f083a110921fcc423913309da1cb41a48e03103e158c3008ae7124614043bc949f0c661a247cc864286930df49f083a11092)) (q (ReplayFast.packedGroup 6 0x111c0a780610952129c6ab40598c7e022c3aa801503de1c6c38a82e30856446402e84db078a11f42c0805882a318fc1cc808b0f121e3428d943b05d20ce496e81712412133421a41118a3a021c0608149053a485c32880f505d639d4068811102ae0544076802d03721e940df8eaf085d06fe27c83c109a611da0dcc3990eaa05ec3c381bf0e021c1c1bb847b078a06e20dfc743037e4a820f7c54d28de091a0a4c0c102920eac03041db88aa10742ce41498182021c0a481db182229d421d8bdd17f62fbc17c80e317d1076e1b581db03de3e242b487f1104a44cc3a784d502b20e449ab943b18ae035c1c58233066620f20f7c1db0182021c54f8ac105f22ac40ac8391025206c40978179094e027c56641db89da2b9c697912b225231d49ab880a81c70564a1d812901d603c404880e28293052460884ed010e2f741b392e917dd052627f833109da2b049b28ae6827f2b2417c8abc819710fc06541338952129c56a40c7a056122487d40c183de0a4c14b800d0182031c561813305d22fc469b80d71f12085c3fd8d3511f21e248b38d388267030469880c783de031c27f85a500c1031e14980c117e207bc149834901830a5c14981ef062204cc0608c05001a13b489583d3064631ea060c2e901ae1204006818b09da29dc4958aef15160c8c1be949b046605aca508847018e030408d882504f209cc31292a104261b8c559832f03b60522099c311052e0a4c0308133027e12a4276912b18f50c460f785a5052e00341ae829303de018427f831114ee2f2c276837d07661e3460b431189fe2b6c276831122561e3463c4297867e0a4c14b84a91af50a5e14b829317e2136403084ff03de0a4c14b834995861e341888d34852f1364149806109fe0a5c099813f09da44a41bd84a926ae341214bc29303de0ac43c68adb052e2fac2c88c16852f13b4894831106f6340a149c1ef07520ba406b829306a623ec25785a51a9a1e2414b4293875207bc17480d706c20d2400685a5279623ec3f98849095e0a4c1f28c9117a6085c3c48c8a85272a4c1be949b25f629ea0f7c34d09da07bc1ad841f07d614042148bf118b23e24198838b05261fc2214c56918090fae1f58d3a883f0d6c0f784ed069a2a2c53b8af315860e2ca4d8501108e0a4ca53435b89b207be0f7834d1a4507be276834d06c2018427f835b001a07bc1f583810ad20be45e58beb07ca05641c888472942529c31c9133023210ec075949f02f22ff43718875002d0fae60d912b18f907be1ad800d06c20d3454586b914ee2bcca4d823303de1d3c423883d02b20e44a1d882510a50d6e1a6808706b60fac2b48bdf05f24d5c5f543eb89da306c894837b26ae34221adc34d010e2bcc55082f926ae2aca1a6c4e9069a34bc280835b27961fc43f99133111e128428f8437067e01840ad80e709361cac1c587110f710d6e1d4835389b200321a6c349001a048c20f94a08693128419fc4d900c10be6748912d0ce90bbe223828883df2bcc55981ef0691021e15b808705690b661a9934885af1ccc28f42d391de23dc3fe912505a5064e42388490fe6064a169c19103271ff43a68193034e0bb2156c4ed05f107a659b8b6d1d222d820e2c2a91d3504fe0e2813f03d10a4e899843701cd09ae35b874a83db0e3c0f6421b86de1fcc478931b030908261358d2483db079ca4841e9838a30820e7c4d7002d071625084a91831065630982388267147403084a915e903be1b087a681d30aa49658127011f05fc2df40878a3a067c043813301ea10a43c68395067205c416d854705422f3c10d8229051a117c3a540878266021c28e80f51ac5021e09980ef06e60bbc04380e9067205c40ca81cf25421934323808f05b20b6c15681c4839f0ce40b8837325ba15340e781ed1f2207a404741ed82ae05441ca817b041207b4120812a839f0dcc28d839527220fac16c41958f120a82077c0ef0a3a0a4c3d240ef826603a419c8171010e147416b82ef25ba0e548ca80ef069a0cfc0ca854726c21a3c0e782d281df0a3432082a081d303a4077812729310bbe154815925960ce4a4c80e9024d0b5e28d82ee810f056c1ad808682670b5c73a81750a3a04cc3d042d389a64e641694087a3d6021a1fac09f02f10b5e16b86c707ea3e4473a820909af034407644d59a5e3a4466e43f585ae1e4c15042d78e620a4c26c82d702621b4c9a842d780c214743e08d31095212841c084ed15ea44a460c400585521ed400282d683c7157c20081e307e910a636586bb0e8610a20e2c1c5039d125e2e585d700b90b661ca817b0c9e023c16c4429839e4a820f4c1e9227910462b6849687bf0bb40c843c389da13f21dbc8ef11ee1ff4892819126964e9a06fc87301bd0ea6250806086b704b40bc4351894231a21a5c7f306a10bb6032834b03090ad6006842284d30584080c71f09350036080800d18ad08560ef827682971a6415a410182020034651410184d2003410a81010296018425482ed1a5636dc09883710a3651ac366938b26e20ab426681af055610d2176c14b00c212a4695814b00c213fc3c38db509422b0c69a8d39087e1e0ca584269853a040608082148297056c0a7807b0202169417480d709da0a5c0a582ed04d22b02176c4af17e10a5e5638bf7042e352a134c43f11d9085e21f86d4842b003410b8ac104d2) (q (ReplayFast.packedGroup 6 0x34ec6d6837b004906be09f800d26ae08d209fc2f10626058a099d35700e22cea097c1f10d8a1c347ce40e3828e1284684407184a6016a023c14719fd0036159812f00e2011c211800d18ae0be462384a701c63182097c2b3008e0d42038c14718ea011e0238071029600543a2812f09d613f4163804700e204bc27584fd0846003400a87450942051c6948d23094e345c07184d519ba240437a8835048e0a545c6412f802a1d140a58071071614043a78423001a04bc1ae855103de50a44238849109e1f0c89987f30ef21ddc25386330c621bbc27687e10916121c24194a10a064bfc0d3811f023602fc07d80ff105620fc351866d117622bc42c87b10a5e0ee413681d9103a16f415e82bb0add04be00a874500e20f0c69484a91a5a1e4c695404789da00543a2807107161404211800d008e04cc56082f903c2147c25384370fb250e4312877715620e440ac8111037604bc0bc800b06424c2a099c01505c61d12023c071002a1d1427684a90a02108c00681df04ca0bcc0998793027e50ec0ac8111061a03c4075851f0122011c00b8178826700543a280710846003427684a904ca0bcc17c850116022aec30a86bd06ea13e4a1d81110ed606bc3678287061a147c09984370b860a02186c35d07163e7a179cac90f262b1a132c0150e8a3e943c984a115e108de00a830d0e89077e03880150e8a12a42808423001a2b045728ae306ba154417c8ab9287603c407584a115da1b140888091293206bc025847a80e3108c00682f306d213ac3ad874d028e0994087814b09fe0bc41be816307ca1f841d9884710921f0c25c873b0fe61a843568a252942371408f811b057a02fc07f80fb107a08dc30488b30d02188441681df07a2131c24280708623051c6cd42f3884600340a384ed002a1d1427f82f106fa12a40b180251b3a366c3c98d9685e3051c69742c7871612a43a6889925de0d7c42486ef0de6120c3ec92ff0c620ab647887f306de37148a8933d06da0ab215ac1471b390ab605f85630cd908d60a38b5883df0d741f241dd891a106443641db828e1284579416395ce051e0a380150522076a0a3c16303b6051c043412b84760dc414685a7086a138c095408f86e2023c07482a91c8e4b2c4304163802a076c0b181dd154a07bc18988c5164d077600a81dd0e8a13fc0ed81ef046a058c28e88c526f629742c88b1e846b1d1427f816303ba13b40f781db0a3a0dfc11a836316360ecc418937b153108d61898aa883bb07bc0ed8163002a1e1c0ee88c5164507760b1826500c20c4c0ee41ef82c607bc59081db118a00520f7c18b084507762548aa683b70ad40b1c1630f1a108c0f7835d002a1d1427f8163118a13b4163874d046a0bc45708c6f11320df4423884903c21ceca5088330fe6490415686ad0d420af408f811b0a06076c40e80bf19f208dc0ee42f1846a00543a284a11af108d6163874d09da0054462835d0e8a13fc0b182d705e22a241be88990a9e1cec40f94a1108e212421c86ad0d420b0c15e85ff023e046c41981db103a204411a81dd82ae122c0ee42f1802a1d1427f82d705c7128456d42c782c61e1c6ca80150e8a13fc1ae81630f0e231427682c706fa31ca0f7c423002a1d1417184a102c60d9c27688c509fe34a4560843f1a46315c4ef851f0882223444786030bfe20cc3f988f124824b5c2818761023e046c15e80bf0d4207bc66e838302ae077437b81450df507be00a807b03b607ba171c1630f0e34b216bc4eb087e161c28f42c787662b92104c2650411058e00a82d71a560d74132806109da058c3c482c7112e1f0c1f283a3064231c41478ba885af12a4159426580f600520b1c163002a01ec03084a905a2099418988c516a9058e1688163002a01ec03084a90492099416b8c7084cb099400a42d789fe0da4275874d06fa22641d988471092213c25c8e031f461fcc35686a12942061c0d3811f02360af405f80ff01f6207411b8609116620b4310868110da0f440ef84850f610b46168801482c700540b18d98858f13fc25482d685671d1400a429787060772149c5a1061d0a16429943a84f308cc3b942739f52121c7cd4253887e2d4a10bc367056e06cc0339225042d091e18b857c84370d749f44217858e4b5a109c33d1771084669a84a11a7d083e9c38cdc83b7145c0ed41ef9a2e129c69241e186ce223c428889680ab13e423c805508e9076e38582f10c8a192c1088ae904d506fe107837504a506e6279821a82a717340a941ab82fa130a0cbc17b0355057615a8c3c8297092400a4115822a052a0abc38305e5054e33583f082a313bc0f0414f8ffa0e349a28195107905260b0867a826b17cc31b882b118d005600a842282530584144411182a604a2060c68503b5022e3fe9133050a4fca03ac13502fa11c202cc15d071e21d401640158292044431f87890182021c068837702a2065c0a7843705120052023c51d00ea2b9200ac78d0732022c0cb80f101d602443c4801507ea06bc7bb812905664b743939209099a531200ac78d0732022c07a819701e203ac048863f0f12146c3aa817b002a04a40d782e30856016426d8046802b4b740f79209002a45e20a7c0870182052408881510f1a1e240cb863f029e055c144806082af13b427f851f0952223c1d287f30bb1053e04380c1029204440a8878d032e) (ReplayFast.packedGroup 6 0x365c1c687951b2a072e16c83a0815703843c78d97033a2d4c0558cc30f2a36542508d2881570584070850b0e2248f46bc860d033a2d4c3c78d9727961fc43fe93451a5203840ce8b5306422e9c0f38c6f01ba2b82015c0e1095e03843c78d291b2e00ac661838106d20e7c42488f120b235e442387fd0e9a284407084f303e2127c9fe81cb053200e408d82bd1b0620740ce850515c202ac12585f116a64a640a7402b81c21e546ca8d29097a365c01584b71af211b467c819d05b22d4a25ec78f01c112de070878f037218d46cb44af8f2a3652236cd2908da130c570446d897a330c2578b53096e11b46c144bd81c20dec1b086cd0aae360c25e9266898703841bd83150636330c5d381310f2a1b346ca828b09e644a460544bd8ffa038441884a6896f038425b8d95044a12ee3c78d96896f532c0b885e4895f067407044a999f2364c07084a71a520d8418e93e91092038422188651b2e018414c843a894f06745a9439d87020e721efc50707bd1286a4e82d98552211c16c8848842b111410a448581d2391a09fc9031125022e09f808a89071edc1534471810e11f4238819688fb010420e447586fa309a238c3230325117e1549366856b13cc41c424786e24e220d5c2b50356091a1a5c34b274d1026204804b24c1112e2f6856a80870ab44364007800e010a031c00700c50cae003832a888f001c2a94027800e009a180c007060111060038b66887f001ca12443b800e463221cc00713a110d60038ab68853001c5474425800e321a211c0071b1d107e0038ac4883b001c56f4419800e12da1fac00709750fc600384bc87d7001c62643d3800e326a1e8c00719ed0f0e0038cea8773001c67043b3800e344a1d4c00715d50e560038d76870f001c6804383800e34ca1bbc00718ed0dae0038da686cf001c6d4435f800e36aa1adc0071a790d4e0038d4686a3001c68e434d800e35121a4c00717c10cfe0038aa28663001c653432f800e335218cc00719ad0c5e0038a788627001c6044311800e2fca186c00718290bce0038b7c85e3001c5c342ef800e2e3a175c00717610b9e0038b9685c7001c57b42d7800e2be2168c00718b90b1e0038c848577001c5b242b5800e35a2159c0071a910a060038d9084db001c6dd426b800e2bea132c007191109760038c2884a7001c6a94247800e32ca11bc00718cd08d61b5876e844b0e34284829911fe1ffc75181910dc6208210ac509044908461068207208507fe84f906f03fe4332107c74b0f390826058943483e30e042a441e18ae23ef20efc7570eb201720edc007158a2adc18a8aa283b3033ca2841bb800e36ec68a8cd704fe36aa08bc00718d903860038d8a819313cc1b1874d022e05ac9fe81cb108e212435086ad0bfe20940d387f3274e046c08f82bd107a02ac06487d10d02206431080e10c5a08520d7c00716a106ae00388fb1ab9065e0038d8c8327001c660414ba8f6052a0b1c5710fd5052e1bf84f306c2045c0c987a6828f1df4122829a827f04fc59286a5165504fe35385c0826704cc7f790cd0e6e444a099c69d0e5e3fbc39e90ce825f001c6a2880f1a65043631f82ee81c7001c6a28ca70d5634ca065c0cb176e1a9c5bd40cb8d4a1aac5c0408d8a221ad412e84988117112c5b54087800e349a03dc38122fd01c61c082e68083001c020405b863250b2023c3dd012500ee1be933b26bd00961ae800d8a0e14ca003c00d000e021c148803b008e0e041598361283e00ec023805b0196001c043800d047601ec2118395004a33e202dc04706c200ec1c082b3283e001c043800d047601ec2118395004a2ac2023cac109da001c043800d047601ec2118395004a0acc27f81470f5e147c446913309a900ee178803b06f60d8427682b309fe051c0b183b31b2d00ee0038087001a08ec03d8423072a011c012c371011a26bc0ac8425021a4e7200ac7530356023a003c007002a0a44006400780b613ac003814b056600940388ca900760d7a038c025025e001c0658ca280b7001c012812f01c60acc27f84ed00b6001c2ca851f111a44cc0388e91011504be0038a9e81c733640658cac80e30acc00a800d01c64d5c03840e386ea00341c791330476001c751938506265074371812f1955016e012800700b62a8465280cb1999022e64a8a9901963272038c0071645016e25082b2804b051c6648007802a00340038025052213b4159800d00b60be418980cb19f24d5c038405b89da0acc27f800d028e1ebc28f888d2266022c09984d4804b001c159800d0a3a2b049ad80e2800f001c15a816305e20acc27f8015001a051c16b82911b2d001e003802500b6003400a82b305f20a4407180cb19f1038e17c8ab080b70b44012800709da003400a82b300f60a4402d84f90d8a04fc0cb811501c504fe1078b3a80b70acc2508cdf046e08441c386f5087e528a003c4ed001a009400a8375027e0a4400381af09f23e7436283d50c22033c574826b0872016a0d7c00d002a0a4415984a11af20e0415984a10a02159c56d4007801a005414882b3094e0dd410484f91f3a1b141ea8611019e2ba43a5826b0b92001c68f413f856612a400a8025001a0b44148838109da140439994a6804b0acc09f84a1095206bc276800d002a0c441488235032e045401284f90d8a038e1758478804b13fc0a381db01c6))))) (q (q (q (ReplayFast.packedGroup 6 0x56e1ae80c5049d030602080c082a700740cf4123808206da065c0cb02462f0a097c5b1064a1d02091c75b01962ed43578b7e821b0dec33a8315054a05ac42384c11079038e00e806081c3031457340a18b8a18f2049c52b0511023602d82d107160aca02dc38106fa0992029c74f0e9a09b2026c15d27960dda00ec19d003900de662831519f5007600e803702ee0134049847d003a00dc075815b0a2a440c0608167002e04ba00ec08708fa013423884d9003a02340ae401d810e11f400e804d08e213640ad851500b6440c029405b810e3f941bc943b009a13641d5805b058e0fac1ed837680b70d84238839f00b62124a1e838680b70d841cf88471092016c3f980a0806f056c01b8178812711f400e804d09b2056c28a809304ca0574163942b22062124a1e837681434f2c1b5409388fa0134238808d82b614541be8361073e21243f99103005d018e1cf88490fe600be017808c806f066407880eb009a11f40488063006e0302031c04d08fa11c407580f10122035c26c815b006e0b4419880e307060b2c9e587f1104a0cca029c36104ca0c64437835e806f0074026811901d603c4048847109b200dc1328d0f06bd00de08c849f005f13c41ca401d89b2056c1cc8339035a126c04380d70dc6007402091eb04be10a421a81b102f20d8404e87d70655007601b802f02b6013419c81ad010e136424d871908e2024c04e867b2932014c00e86830f4a178414e80630c2d024e0ad86fd0671018e27383a310921fcc0464037805e056c19c81ad09b2021c24d86e301ae01340318471006e0a7c343825106c208da01bc6830bd100be0ad804d067206b404384d901c2126c07580d7174a1c4c2388063090251cc33d810d08ba1bf400b840f1d9a10dc611829f005e0f740fe80a101261b743e4918f247e42a401b90ba81c30b8c21a833f07b619ec1d440c186620ee41c183db069902361b081850326048c1ca4063809a056ca7094730936116c37e943b05d2232c2d4404d89b2018c14f815b09b206740a980412816086c0bd86b50b4a018c3d0808d03560132046c45501810136031819d02b613640a980412816086c2268253009a0234128808703260c541e8408d82b61d1c37086fd2459013626c85a5033a054c031815b0082502c10d82530f421ad404e8179037a013402985d50e8e1b8414e845b06ea1724070808c843719ec05185df08d614dc00e4063a816056c33d806283b7031418941b786620e0c47d8352812b2c1c216401d82f20074181822f1df20c0410d4063812a056c03181ab9f26537c1e4406382b6018c26d947280c706743c984fb03b613640a980410b4a018c3958095004606ac0ad86b50a2a05ec272845b04ea0a1c0db869b010e0e8442687df04d61a0c3a5426b82a606742d2815b0a2a1d1c200826b0512035c8de4275833a1e4c0ed809502a601040d585a502b614542e681e304d61bf404e80490602161433f825084d710b433885a883b71e4c0ce81530b4a076a128c25121560ff4856425187ee0fcc85f41db8d3a09ac02084f104a20cc40ed832e84d70e0c1af865306cd094602084f127961fcc42480870cea0ecc0edc91f0375054e0ce85a509b209d4a058095033a13642d2841f06c210a4135815b0a2a10d40a983a9247a063c371833f03b619d4152825082a713642d2819d04ea1e4c0ce84f109b2169413a841f06c210a435c82d711f60cfca3f8153023206143f986be82a74d3c8f5815b02f20b6c2a38153009206c41a2833b0e69054e12b81530e9509d620f8361085209ac35c815b0a2a2b843178551097e0e844238849226620943f98775030e061437180bd023248f442d8179075210d40918275067e0c5c14f822705160b7436382d685cf0d8423a421b85de0bc417982eb2796459410d425184a2211a11bc351046e0f0c3eb82e685bb0dc470184b90d3a0b721a3c40f0bd10b668ff82d921a2197486542d9a3fe0b6432d90c885b319648ff42b7856e0ffc1fe83e71e510ade391840307de43ca125c00b217905961c9816483e3121c244902e8297420c10181fe81c30cec1a340ab89ee185a015d11527ee0f22012cae101c200946618d290156360c0a5802b19f206740f88b528057038457080ab1b06052c69484a701c20094661802b06362e9c1bd87951b2a13cc1b088310a0e050c3ff92750fe623c408c92f91b8a302c05e81c105161d9490f414b9a52364c15b8d9704960384012819d16a61e2c1bf850702963652125c2b71b2e03841b08327174e06745a9878b06fe36542799129001a092a15bc361070214148bf86e9120e0e743e1832727aa0f945d3824b8496302a055cae101c234a40558d93056e365c253802519860d84221850919f214cc0b082a918de487474d86e3174e0c9c1ce42b79b2600946618d29278233e4254837b063a35e4a3d843a8157038457084bb01c200ac0558cf906362e9c1bd87951b2a13cc8948c0b033a2d4c1e6824b851e31ba012c2b71a52330c0708ae105b2360c0ce8b5308c6364c125802518dd092e07087950495118e16c8d8301c206745a9837f285220dc6cb878b1b290b6607084a705b2364c191835d06fe0e6c42388490fe64f2c6bc84a90f52118c6cb42d980560c540558cf8849703843c78d970702365427991290056302c190828f174d07c61b080e10f1e) (ReplayFast.packedGroup 6 0x514406b944a86b3094c030847d24e21c2c0cf941b25420564a2880d70c4a07541ac837d022d0d6627983610742380c4238849104a1fcc13b93a702ba0b0c125434d82320ef219cc52b020501f6043807d032d0cce406949285b3142c3fe879f2689031e063848b090e4072118c2bf1fd501ce0398102837f1224859417b869a12941c140b38166471a09ec6970e4104d61e988fb070d045640a8880821b1fbc18140918b1a1ce404840b78e7e1634048c30320760bc203ec02f04fa11f40c9402f80ca1cb4211847d08e204d43d183a310921fcc01781bf004a1cb43d1819f073205ec23e819307a20a941bd841d0e5a11c41d188490fe600bc42587bd108e20cc41281ab06ea1d4c00e80610dda509c09b813d0672035c03e81150c160d6408b82310c523e1c0868751018602fc0ab85ad0d5206a203ec3390a360e640bd84f90ea61cb427280b7084e1e142a680f10842024423c851b07321d9c03e939105b104d632a816680cb0c4c09a884911e20194608836106660c741918be917ba06749e08b0f050e01841bf8c0f208e023a199c333161e0c4c0328c1107521e2c60743a986fe29d41898361026a212447887f322ce411c9fe8dc5011e2f74602869d0aae1b6a199c19d062504d6189819d06c21dfc587406588d2211c032913300f6301c189801d03d62c3a032c469180a29d418984f106c22634423884922661fcc03d9475030a301c06180bf0a1601940ce8b0e80cb44cc03d85090a663a8c96f80650fc61b9c09a42fb83d6211a125c2fb0912092a10ec33304390dae175836a85170e3c145438b85b604641a5436b83e219920f9c1fb03e505f60bf817d002d0d7e1ba85c923590d460258218868b122c7a3433f867e0b2c16390ea867f438c12f90f88677097c87643338912121c819432ba6b61092192c3dd0b690c5e1ee85b886130f7420c430387ba0fd2179c3dd07e10bc61ee83d880470fe401142ef87ee008a176c4b100450bae21e802285d30ffc01142e38956008a16ec4a300450b5e1f7802285a70fb401142cb87ce008a163c3e100450af62018022856f0ff401141f18b5e008a0dec1f10379091e2bb824683c3199c0f041138926044a153c57508110a1e3c5847c82830504a5242758f2a11f2138c4f305a509b61b782ec849f0d74127426b89e610c201ac4f3006906960ef827080ff16ec0d2807e84bf0fcc01142538f1e054a117c7030d65087688290250936122c03041e38b3e168a0ded01f09164402070c0e11821066e011849522e2078a0b6c1bd082e008a0a7c0230bd206f20a0c4f708f9040e20a82b7004502de0bd84e5016e066a06fc1e30047345c0a78d5b04a606740b68d5700460df40818361074221245a080df00c2050410e81511a9d08760818d5882830a1c12940df82060d8401181410a0e003448e80df15ad05b60818023045e094a081c25300460df41b083a1159a09ac0814023804631820a0c275004a1e44129408f8742211c3a681a709e609f442487f30ffa0f7c47140238046094c1538274804713cc12982750f22023c1bf802324ba0092047c14f011e094c0ce8b4a811f008c1298791011e2d1452f825f11122d22047c16d04a5008e136814f04a6008c6018791011e1e2c600408f843a2ffa011c26d1682094c13a83970f161e44136837f057a018401187ed108e1ff4418878f1aae023c0a08d58811f35b441b8cb480470dfc1b0802326f24d540118831011e339a15ec2530fda212415e8299054d0af6129878f1aae212447882a71b92353a153c78b1ab10a1e14c8d5884eb053c6ad40c9a482032210ec21d161905b607a86510a5610ba0a7cacd02da053c1c084f322522fea0b6c16d1ab1053e0b68d5906c60a1c0a78275004a1424299829118c10a1e143816d15ae053c570838104a620dc153428784a60a1c0ce8a5e850f0a1c6738253029e2b8422182a78f32355a143ca9d06e205b456b83630702117a0b6c14f1aaa1e5c129414f87021d3c129826d159a0d841d089f5050e2d0442388490a124dfc3fe913302da23c43bc877722760644894810328ea0614315862701b603646ac80c30212053c99e86910d16180c29c41eb8a120e343fe913327e61ddc9c281370dc607ac030428ba6f2023a143c7f3099d09d65a0826d833a094a0b6c253226612fc27984f11ab2353c1358d5b0f2a4aac6ab86e30dd21bac0308ce70a1611540f58ec302da2d02135c4f31ab2097e3c582528207040c3c58d5a820721243f994750f2e009405f80c325f20d840c289f5108e44cc3ca8d5722fe0184032801d168101963a791330ffa0d849a293f31d464b7c9bf844300ca042437286270206186c153814e84a31d6c32a879902cd08de0628c0484430cec19e822102ea0c22117c19d1ab20d841be8899108e2b345a087fd01ba00340c68709021d08764398bfa843721cc007414184922d04030800f89e6141c1bf83630e9a238c1d0938f0972380c42388490bfe1ff40d387f3032237140a0813b015200e400785270c361a8c0068239107e2074420868d057a206a10cc3cb29f20f220dbc39725a906c607a941a83130d8410c933d0d3a17f414590930232062410e41ad998a1ecc1bf8d7b27961fcc42494648357021c1ae8192833309940ad825c82cf067c20e802508461e2400e80410f26009a05cc0b906b1)) (q (ReplayFast.packedGroup 6 0x1fc0818177044200a2058c15302920584052940b02f23e4c0b68125012501d60a9814901d61e543cb8075014a0f240a7407582c2054c06780eb0f2e132c0a484dd09b6144403a845d005a116c0bc810b016202d408e837520d6089c18782670e3e172208ec0f30539042e0b08d1081d7033c265814909ba136c288807502c203ac306906b02f103ae0b080eb01e31a0c06540eb8292187c06784cb09ba136c2888075079203ac264833e81d7054c0b681490c3e058407587910e3a075c116813329f6000c07185eb198903ae0b0879d0ce60a22071d10b05de43aa067c15302c2087a065c5e9004600d414985e081930ba4165825f1e39001e0658797000d03062339198814306b4045407f824a19dc12280a0807342d415390a8806b17a4011917080530aa4134850b02c24cb472393cd0a5653ec187871700ba012420d82270129003e56080c114c2003c284836100522a7c20e803515ca09d45718443156200e41938a6b075a2a242a8879715c100e600780c114c200a454f803515ca09d45718443156214241b0837f124610741ce9147262651dc3718add108e1ff489981eb15b613c424f816b024202a42cb8663151100d60608a61001e14241b0837f12461074279803915c60324558938715ba033c1128ae115b600d424f816b0f4e048408e807e806b00a454f80c114c2003c0648ab1006a29d41b085b309e60c6c9f68a6b0fe20622067c799083903260078361018229841bf802903962a7a01cc00f018229841bf8029153e110c0648ab1064e29ac1d68555151200e453a400f883a2b9c007879115c1003e20e8ae701c61e3c5718029153e0a1c57282e1018229844398a750aaa29ac19380cf001e2b72071cae70182298420e8ab101d62b8c18e83e315ba038c067c36101822984989884906fe1074a3d80ce81930304530837f083a51ec0f282fb15b500a60608a6115820dfc064841d106e2b940858adb005203c2085c41d019203045308ac106fe20dc57287c7108e07ac078c78b15cd03260648ae515c61e5420e40c995c610740758ae701921e6457040c99582030453080c910e629d2064cac1018229841c68369049203246b540eb8f1e1072071c78b15c9033e14c8ada8183067420e4097835e009c1e8408d82d24e32026c3bb02d9009e085804d08fa0074013407da3fa01f2026c08d009a09440058086811b11f40d5841d009a0944029935703b6108c0468159072213cc6e287f10fe620944248097293a0b44188828504f1025e6e287f310921fdc41184f3011a0c64159826504ba0e6c15c8278809b4d5c012804d08a610743d087cd09f2025c043847d036a06ac030808d0742212406085050aa2045a060c1990631025e1ea83750ed618442e481d9019e4f72026c391000e009420e815908fa042c9ab943b01d603c406b801d00c2013404b81790232021c08b8d0f0729025e040810505d6028c00b82af012d013604681ab0fb61f743ef91330fe6213402683a1259a0aca031c50507021eb2003c65500c6059c23e819f000e030418c833107a652744239133003a3a4403040c1883a19540b3875b0246195403181670eb611f40cf8007037623ec1c382f901c5018e0cf80c100c605ec0714063800e11f40d5935b018211c4046806281834d6c23e841d04a204d427880c106620574895800b069104d61b3838306ee13cc895800b06190306003935b011a11f40d593cb0fe621241d0841d04a2048a003c47d0caa042c0b3878d09e61d6c20e8471000e03043ea81348297052c82942dd8f4a094c3d04125824a008c3f542b186ba0da41a9424da33a0c92116c2eb0049008e011852b0bae15cc2ba82b10aee175411680230f16093416e8061003a0cac6bd8d2b16aa36640dc85f686570bb45a68d7d1a4613cc1fd838b19790b7617182dd1af5093623d81770575008e12682b10aea175c2ea8471004509362e885d7089908b611682b10aee15d42b885730ba217543d1879d0eb614ac0fe8003218243a4298910c845b0cac29585d50ba21e742ba832b0aee0ac4001822d0ae617540fe875b015603441268f6d0a623d8a195c5d10baa1e8a116c2b10aea17442eb822d089a008a116c2b10aea175c2958023845a008a126c24d02b5008e85580231e250aee15d8f1f05ae437215dc023058e3c9a158c2b10ba200920adc15b17dd0ac615885d70aee15cc2ea82eb15820aec56d8ae325c209f454f42bb85da2b8a158c5d705d610742eb82eb0baa2b042ba85710ae62b8c57284f70c2e05043c58a75153e2b9ca4b88490fe64f2ca148adb066e0182148c4950e8e040a13bc52b02d908ce5b6807b16d507be207850d020502e605c84e48363441c16990f482b7019460641258cd617a207ac49d2305016e38887aa8017049423e8423021650ec07a805b003a01841b0815907422124140819325de49040054125824a042c08b82910f4104960d78423021610741e682808073526c11980391091042e04381ef083a11f4238810b0746212408b807d02b6064a085c1b1033d00e61b7874d0fe623c440e93a71b8a454481880390216049434f848283df1e1c0f7835304a60d6c385847d0662067c158941b25420564a2882d101ae18940ea8277104e490412541ef86c21e1c3858253083a11f4030835906560cbc0f7800d108e0aec412941b2542) (q (ReplayFast.packedGroup 6 0x116c3ce8141009a4e341eb808d030203dc0f740e780ba0254044812301ea039c24d849502ea116c36b82db020608a42f441038246125422d87710a89039e07a859f006a178c071c0a301c6103a02ec10b022e0254009808900ba039c2cf85230bce08a416d40e78ee219ac9c6405d822e004409185c30822077c0ba840f01c612543b884df08b60ccc335805d0a8e17ea071c5231e0d02560098089025a048c0bb81710936167c208810b0f96064a009c08900260584a39849b0996136c26f809502ee04b43e5409584d205848f5812327ce4cb4a1180170056178a044c0890d06007e34a84550022049c0bd857f003e0f0404481350cf6167c0b08155028e505a044c4550129007e22a808b01290046008819d0cfa022400f804d008647e469540118022003a026c08b0046136c268401f833a19f40758123009a039c0fc8685092a15c430e859f003e0532008c67d01d6048c008822d009a039c0fc8685092a15c430e81e3003f0a3c23f920e8023007c2d580110cfa17f401287ed166a199200fc01f01ea0224008819d23f2366c0d687ec803f0224008837f033a19f42fe80e301ce08b48fc801f1b31039e026809481c715c40f086190bf24e3204ad47302ea040a045c123006a1252008c089033e067407184db009a467c008817502da058c9c640118112067c026919f09b6067433e8123032605b40bb808b0022026404a404d88b6136c044819f033a19f4091938d03f2039c0ba804d0146065c02d40e7882a125c2c140e381ce03ac09180e317b251cc0fc8175081e15ec14d8b5881c706943428089033e067433e8123233e022c0ba816d0ae2066a045d19f01d6039c0ce867d02f2064c071808b01ea2d62045c53d01164dc411582da834b05c4a39419f8d2a049a044c19d0cfa048c2bc8807023a115434287670a7a3cec30c929706e204c4044834f297d039e0758b3b0eda067433e80e70eb61e72073c00f01d62d5c0ce80eb06c24f2442487f3108e44cc3b3838101ce12fc8949475030a056c05e8119024e2d349e58b2304c221aa0cec0eb01be06745ab825301be06746ce819d01be06ac42387ed1a5906760cf819d0bfa0dbc279933d08de069447741ad908e06ae89992df034b18940b4419f833a094c2fe8d2f06fe007a0cec25301d62d640758b3b0bfa0e0400f419988aa05ea071c0e3056e0cea0cbc5710a25064e01a849a815702ac15b82d321ed02ae87e82cb2211002e055800a83130d44005417ba58e002a059c0b3001505a616c800a82cf07ac005415d8432002a0acd1c70015055e10a800a82a70894005414f90ae002a0a5c8550015051614c800a80af015c00541358652002a093d3070015048e285800a823b13d400541178f2e002a085c79100150406287800a81eb1e2c00540f18f32002a075c19d00150396224800a81bf1e5400540cf8f1e002a065c52b001502fe292800a816313dc00540979a560bb46914093836e002a043c6e900c501f658a888916d901ce8ce932080b70bfc0054053888a002a021c22d001d010620980de805f0ce400540238bd2008c2f0400b80161072013c17503ee1622005c087001611c4017865502ce0e8c42487f300f9002e043906700b60a04021800b004e00bc32a816706c6014c02083010736212447887f304a201cc08782f925de0cd437986ef087247f499e844b22a101ce00e81ae804f009c0cf405b8f1a00ba029c78d00a5002e017878d010e002c029c441004e10fa005c02f0caa059c017825100860ac4043878d00a6176c32a84f322520e8470184b9108e212434e86ad1066069c3f9874b274e371418986e3023e02fc00583d10fe64e9c08d883b0e1e222c2f8806b0c1222dc351402f805e021a021c041032500be0208193033e062c04b802f05ba0d8418a93e910921fcc4788847106600941bd82a500c2108c3a69151267a22249d38dc5034e20742ff811f023602fc02182390f8a186c24881450dee222a021c7f31b8a02fc9d3811b023e23c48a886ad0d4213cc3a68833054a055c14b848f0dee1234021402f833e11f43ad805b0f0e007403084710746211c41988490316064c0cb802f012e031412794272766045a02dc47d0356067c013843f0742211c899818b003a01841408e91012d01362bd83ce800b1d641aa8357068607440024049a7763712015c5cf0cee19ac12281a48053054c00984491d5d004e0b0802b282a004c0a9851102c20124388849909be137410982570056538402d87990f2a08bc3068011020205240398029245e03d2014c74b02da0394026401382c20124388821302a600ac0088013024e00a2026c74b009a51b4259407382c2054c015804929c21e64306807302da088c150407382a601243cc802b013a0a82024c02b02c2054c080814900e6027402480450162024a05ac0fb001d02c63cb82a106ea46b41af88070415024e039802b013a02c40a9816101261e72058c1610e3a075c90b81f4812719cc0494075829608440ff40738056058403a807280ff01fc17482bd221501fe79c82b71e6901d60b080f080e753840b6402b82c200ac83987110512344409280728057054c0a4816100ea0aa403f80b10c1a1c449978213005200ac0bb82770e921fa2058d3c102a60584065879d02060dcc0bb802880ff01d40588153019e1174016845b0f32) (ReplayFast.packedGroup 6 0x158c06186130bde22ec304403d807a0182034c11d02621b0202fc05f1ece0b5c76b405f85d20b2c76a405ba3d202ca022c045041202ca01ec10b00b601a402f83c70a86468401e80f1005214fc099403d80b601a402f803d2342039400e80f10a86045c03f9265014101a607280010d0605b202fc0f101ca022202dc6830002430a025c7bb01f603fc76d403f8cb21de201cc04b007a1e0493b86f10796063c08e80df0d92033c071806102ee05d423c84cd08b203c40218003000e330c01c920701e6056201cc1b10156195c015d0f3091240a2003c00729ad009e05f842a8047032c00880cb017e00ac01c8125004e002c7a7919f0cee008c1f48767297500e6065802b0ae219dc05f80df03f21862013c02b0ae2009c33b80cb008600de0308175018d00ae06580490f0200ba013c67705a9002e06482ba800f17ac1184001806e002c0ba867b00d61b7c00b8537000200e4015947308b6137c26e82a7093605dc240800713164d0418282e12816090441482db004e41747dd90610e7e0302013c0271fce43fc15f805a804f1cfc2db820d1fd20b045bf4007a11e3f2481c873f204e46cc1814001801605dc0c4848102ee05d400580370cf60a9c0158039000200fc003947308b61b7c24d8407002e0044053805f2132402c013852d0a6a164c84e91ed23ee1cb484f83030586119c43d4027821201b40138f7310c6219c8cd830306120c7418f89650242183a02fc73f0b1a0c0c43c887f231e22bc178806d2012403432e855b064900fe7d78fcb00da02dc1694007800200e40158175006e002ca39845b099619ec15386df02ee1204014860d0b12075c20380170022029c29b8e4728b21dac01f879d1f963ed47e6820d000d00fe2c482e11c8e516401f858d0b6e009c7f94001807205d401b800b28e6116c26f84dd09361b8c33d82a70dbe012c0bb80eb09021e6c03b898b26820c140529193005a0b8438e940b04820044053882905b601bc39f858d060621e48c782f1000201b402f85b7000640047ff865d0aba01a202fcfad00be3eca037c481007e3fb47df873d05822ca40b98cda807f00fc7fe906f00da042439e810c807f0afc01f902d00b71cf42338cce807f01b4084803e804f01b4013403982ea00dc00586df00b6005c053802b28e6137c33d82a709360ed40bb848100de00e483f8fd7202a1e6c4c5810900da4134170803fa50a068c01f860680df05d401b800b0dbe016c00b802b28e6116c26f84dd093619ec0bb806f20f63f4c3cd898b26820c14824940b048220a416d90bb0e72119c1628cce80df05d401b800b00b6101c008802b0cf605dc240858d00de262c17084ad079e156403990c520323f747b9806d255101ce2c6809100da404c80b8fb10cba01a2037c481200a01b404884ad2105016e015800b02ea00dc33d82a70052262c83d82d320fd00ae0ba800b0cf60a9c02d807300560b2c169814a805701cc02d859b00de05d4005867b02ee120420382f10022219c8cd8309010612042cd806f05e2219c8cd830310d222bc20381d5054e024425683cf0a6e434c8fc80750ab200aa041c2a71fae119c25690cc80e7016c2cd806f02ea002c33d82a702ee120403582f110ce0b7c8cd83030e7a1cfc03982e5250a12b47f640738cf60a9c256902c80d7002c0bb818880b7002c0bb818900b6002c0ba867b054e05dc2408407002201ac80f90210e7e163c103855b00e60c0a035c67b054e120403582e501063f9c084810d0e7a12b487f40838e7e0e9c08a830280b705d4005867b00960ed40bb84811fa6404401c858f00b6101c00890b3216e156c32e8069095a42ea034c4670e720934184405ba22a453c82490bb04060682015c65d062d009e084922905e1002e034805b02ea1b7c034801728e6137c26d84cb093600dc091859f081600443a3802b0a26096c04188170f3a015c00581cf004d020e034840b02ea126ca39874709b6116c8f6938c80d305d424d803700520174a75849b0b3e048c3a3810b08210176065804980920adc02e404980920b2c12f90de809302348734037819605dc051809d02ba0664014817501d60044024800f013200dc009809700d20bb4679831d012a42aa034c097010235ec278822700d2041c890947480d302f490f83a4806f066404b87f5006e42ac7ea809508ca064c6bd8117010500de0348036813305dc051809d02ba06640078049005203ac1168117012e097c15b87f50132020c67d8d7b1b3209fc662408385da020a04cc19900260a540688f65074a0bb411b40839afa20dc65e4069864601a2024c04901e20092024c25301be03ac0248d9d16ae34b407387ed0c4a05a44234049814602740bb815d03321954021800f04a60044014809901d60204024808316764dfc4448c57051e2fba041c1fd01021fd41b083a1108e212442687f311e21f7c08281070152030c113933d0c06000c09184f31112454499e86ff22f61a742ff880505b620b43f18b228093003c0758cff1afe2d64697827f10e63324608804923d607041b88083059d039e6ce8b571a5a14a496f40e38246047422a817710ba022473181c2812b0bbc85f408d858e43ca02ec2d305de4372009c09527ce0254009808900220174073808d0b3e505c01a936d0282038a046c0e700ba03ac04480110246126c24a877102ea)))) (q (q (ReplayFast.packedGroup 6 0x518207ed35f001d03ee742800e81f3222400740f1807a3aba004c009001d036606c800e81b7036c00740c5818a003a06ec0dd001d03a6083800e81cf00f430c40e581f2003a071c03d16d1034e01e879c8193003c6cd937f18e1030e5ab93f31b390306a3a8dc5097e06445ab40bd8d9e035405f915d007a00d402e40bb814602ba003c1b3000d02e60298128816f014c14440b380a60f5a057c03d05410126206804880d3115c03440ad80a610ba055c0532719029e01e829e814b13141564097807a083a048c03d053901fe0bf80b880e7014c06880ed248a496c418813701ae0094016c651085d00960078cff012208d200fc1370dc6122ca038060803b003c01e8025000a1d4c00e80f501d634bc59d802d1a564dfc62b801f1a4601fc66e8097014a328c1b980e900e5029625293cb05ee018204bc07f19ba007c691800f000a03d4697803d004a03ac59d937f18ae0eb40f38ca310261ca203fc01d000a03ac59d80f51a5e00b469593870dd605cc030407386e61d4c00a82a9090a4f7c29b807e803f003c002801d01d62cec07a8d2f007a00940168d2b26fe315c1c68167003e1fc4030917f270e241466e8803248a04dc0398bef01a208d4076809182320a84185817880e70014007801d01ea34bc01e8025005a34ac0758b3b003e01849c38cdd00f2328c9bf8c572756035c374816711ca0dd41478b8d0b6204bc34e80570bfa04fc312842e805b037c002401d800a014c06f801d00c20b8c695401d800a007407a8d2e803b014c00280df003a2cec284802919ba0e1469586eb1d4624144018191012e04dc33d401781ea00160538053001e34b4279836f015a01cc002847b0d3a454447b9125030e02f408e847709b619e404880a7007a00944448bef02da028c00b809f018202ea002c0a500c202b40398461007a00940078d2d11122fbc0168d2b06de13cc0758b3b0a0e001466e83b1070a02cc6518271016e2e32002c0a500c201cc08e80af01d62cec28380a707820efc0028d2f020234b40078111015603040fd81f302ca115c328826b0ed2315a060c03d01e60a7a057c053014d02960538073005a0292048c0ad014e01cc0168091011210140cc4091815e3374056807308c200f4012800f1a5a22245f7802d1a560dbc2798061012203ac59d83b1070a141c6518271016f07049b54091815e33745c68091016700b4695831f0dda01cc08e803d004a003c696888917de001469783b1028620c417a8ca30ffe2004151837104d620d426f82cd0c16315a057c0ad00e600b40028d2f020200f407583930f522cec9c880610a0e02ac7c694050bc502b6039802d1a5634b408c813126ba1a9c65140ab81d62cec053803d004a003c696888917de00b4695855501460a3c6518c5722ce0e241db40a780e600f40168d2b000a34bc08080a7006a4574054c2e300c1029e1718061000200ba039c02d012e003c69684f306de00b46958d23206223dc8928187017a23ec65192a5023200f4012888917de0014697810100e6091c0538cdd072615549c940a780e603ac59d8d2d005a34ac691903111de1ff447d8ca310620184029801280e703ac59d803d004a003c696888917de348c47d8ca306e200b4695903111de1ff4952811900e649fc66e883100c20004049c053082901ce0078d2d09e60dbc0168d2b1a4640c447b9125030e02f447d8ca3254a046401e802511122fbc1a08599007a00b41a0800f1a5a13cc1b78d2b1a4640c447b9125030e02f4012888917de23ec6518371000a34bc3aa8b8d235a07243499189053e0e5c8ad809302fa0a0c09c402d800a033c6974005801e34b41b784f30e9a00f401289df01d62cec444937f17de315c03980a702a601849c38cdd051e0e3c0028ca301561fc44779431030a1d8408c869d058602a410b802c81570e3428487fd226613849a293f30eee4b7c05685f50f8a0772016c11108a608ec1b784f30fe223bc0c38763017a17f413380ed04860cf496580d3078a00b2054c11d071a14241b784f30e9a11ec23b869d089e4d748a8811b023e23bc3fe913310da13849a292df015e17cc0ca40a780e6003c0758b3b007a00949bf8c571a5a22245f7838d06de13cc69188fb1946032c0028cdd270e01840ab80a906ca029a002c005051502a600081ab0fca05e2053c175001501ce69680eb16760e34695807300c2055c0a98096809f013c033800a814b014c04440a1871a055a04ec69d024d026679b84871e4d025601e880880971eec0258f4101fa3b62005c40f001502460758b3a811f2e341a58b08811b00f401240838fda45945f6407f807a0d1c0b640778ff20e8203acb090b162eb2036c747006901ae0358487068901ae7a584891ed100f6078810b01d601ac59d806d00d600f403a81171a5901d6697807389e60dbc3a685070dd20e3415a8f71270a41c447f89050fe60db4401826d032101b6695806b822e0d8401e800f00da01cc031837f0caa01aa039c3611b3600f40368d9d00df0dfc0a8808e80db03ac01e800f0caa2d641b085050702021c4a98b6b00da13cca4e92ef049212e470188470de61bbc2b191330cde1de2036cb6b10be2c4a035c3610742211c89987fd0a0e238c922813b091a01ac6cc93851b3901ae1b083a1109223c43f987c3108e1d342798e0323fa371499e81a7098e) (ReplayFast.packedGroup 6 0x50441918009165a2d8c1548565038a4b2c0078b4d022600343f887fb226623e46e4823301621d4c1b9807310e1003e000800f01c500460008011002b0e045ac40118002211c899877516b1003e0988079077a003a006c00109e203ec0c2834d162900261c080090d85002e3748b588013000c0008b3f063a0c8c1938b39165a07b458540058006001400c80a8800b000c00080eb05da2d32000c001000a001c021818b0012005c1bf8361039a1ff407a83a1109221340ad87f30fbe03140c180c104f603a2004c009003a001c001838d0e9e010c1b081cd0fda1ff489981a710922134046815b268a4fcc96f8ea30fe61f7c3df80c5021a036406d81090c4e18ac37280e9022200cc30240098006010c06880e1011a07c406580091ed500160008053000a03d40058019014203846bf80830039002e001800700020014068805301ea018428380bb002a004400e836110ca003400587ed18ea03bc424815b01da04dc3f98024802b000c00380610dd24eac06b804b015e02443928473027a3bb2008c003094a35fa002c01500a60064002837f000e02340ad80f90021005600389fd021e141c06980050eda0dfc08281cd0ffa02340ad87ed01f2212463987f3007900466be84f102050026003804d0152000a000c01d001203d4001801100020b8c087400180220024000823b242e19441cb801501ae0a3c14691950b510056003803500861fb442687df0202020401740018006001c00881d30002005400f81370036037404681f1004604940368ef68047010c0788fa680370dfc00d401f86fe063406e801b98e6000c0a88c68802b001c00a4019800e0222000c37f0316035c0c681370cf6001c07b83c900fa00040204011800e00240c580530032043c00080890022024c0a787d3047e15d414d921701ee02ca00cc00903a6014c1bf925b01ae00b400181d301fa0d840378c728013001c00480d2802b1154000808b005d0026001800900160dd41b0837f039a0e7c3fe8167011a213442587bf0f7a0054664801919fe0524030803b248a096463a80d7051e2eb42d881a90d3a015c2fe80230cbe18940564019800e000c1b0837f073e212c3de884d0f7e2124417808d039a0dd443282a500c21154044805303e2044402a85fd0d3a02f43a082c9003e1e9a00ac003039a059c1d7807900c2219467f400b80060c7419181cd02ce33fc03c8cc88013000c004831d06460c9c1b087ed108e21243f9800b1afe33fc6648bad09e212d41de400b8006021c29d80608013000c3a9836106fe0e7c42388490fe6032c004800b1afe4f2c664801300c200ec4328c75051633fa009c0070002004c049400b800614ec8a380608013000c17182ed00c214ec6bf40078e5a000e0758003001233ec00e80070fda211c42487fd1062018429d8d9b01ea36640a281b91af500260018b55003a00241708003011a002c6cc83630efe211c10d8061278214ec6cd400b8012000c046801d01ea366c064801500e2056a004c2e1000600740468007198a0d743bf884710921ff489987f3279635ec0048d9901ea366c9f9801f1d45002610d814500c1001e5aa800380321d243a380cf0196037c00e808d006e00e4022813700060d843fc8077108e21243fe913311e2030c0038061022a03fc22a8771016602ac35b87d30c9203da003d24516b200fc99e4003803a02340658019006e01140b880cf0e8e1d2401c85c70bbe002c004940b02be045422a88bf0a6e080400182db000e2de2004c01d011a032c06780190e8e1d2401b8039001601140b885d30b8e077c2ef80610012006ca2180d100a203340b7823d010a002c02891e7009e000c0038b790402098c17e4009819600643a3801d011a033c3a4803700720264005804502e2037c02480d7001214dc00182db000e331c1b1802a80130164004803108c20bcc44087cf008e016c22390c7093a081484d405ba1661274102908c80b33d9c2238f6e80930264139804b01ca121c7b34045819e1d1c3a4803902f204642ef80df0092126c03081790016092c04a94e106420c6c3e9805b026203b402c8c988073177c06f800102ea05dc04f843300c211ec05380c7043a0d84022807700d603b44238849016a016489988f111c607a45a6807f0eba1b6201bc0190e8e032c046810b0072000401b4039811a00643a487470196007401c800a8093023c5d540398216037c3788575234209bc00180d5024e063c0038061198e026402f836301ca00ae4718b228033032c00c802f0072017200cc0cb003205d420a40198126007406580cf01be023400080a3013601840538049008a03b4031802b018e02943718075041a000c03380190a6d018e1b087f90742211c3fe80970dc6018c5ac8d9d1062086a04bc7f9074221244788097037a01ac34e865d016a1d7c4718b56814b06fc80940498196012203fc7f906c20e844248b5916ae2d3428280630dde1bcc25c85ff08a202942a0403f8a0a00fa039c0bf00fd00f601e8072804b00f4012404d807a0132045c03d011501f601e8192801f01f40074043807a010a08ac0bf052104461b5800e821b08d4007410b85d6003a01ac03d00690036006800e807700ec0074071807a01c2083c0bf02550296052800e8097012c007406d807a01b2082c533001d040e894800e8203041400740ff817e)) (q (ReplayFast.packedGroup 3 0x44002800901ea003c13e8b2309e61b4458b8e0302a20b9c34e8b4d023201a423d84cd077e0aac01340118006018402982e2801f00045ab400d801203d440b800300020d84005837b063a53944248b5728f605145a6400b80022cc2004c003001a002400580610dd61b8c0009409166100360008b588017000c000800b0013000459d8001002a00045ac846900060004423913300f601843bb84bf10961ef442487f310660024046862506c206140068053016e02e409b8b310026222c591400d8006000408c802903e22cc418e93b70e8202745a64009802250fc0018001000e00841bc832d07020c1c3618b0b0746) (q (ReplayFast.packedGroup 1 0x1d54006808d01ea003c27980f904fa019459180050ca2485c1cb828b25ba1534083937900161fd4073825501e60c740e3934702d500160018001001a) (ReplayFast.packedGroup 0 0x7580011676000400380030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33479 : (runProg 6 (evenMask 217) (s33479,get4 s33479 0) p33479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h64 h72 h76 h80 h88 h92 h99 h102 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7317,(R u1 Z3 1)⟩,⟨Z992,(R (R Z4596 u38 38) u102 102),Z992,Z992⟩,⟨Z1837,Z5471,Z1837,Z1837⟩,⟨Z2743,Z6132,Z2743,Z2743⟩⟩,⟨⟨Z141,Z3732,(R Z7584 u92 92),Z141⟩,⟨(R u88 Z1180 88),(R Z4813 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2189,Z5574,Z2189,Z2189⟩,⟨(R u128 Z2883 128),(R Z6526 u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3883,(R Z7785 u99 99),(R (R Z374 u16 16) u24 24)⟩,⟨Z1402,(R Z4901 u72 72),Z1402,Z1402⟩,⟨(R u45 Z2385 45),Z5688,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3026,Z6808,Z3026,Z3026⟩⟩,⟨⟨(R u14 Z688 14),Z4306,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1557 29),Z5350,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),(R (R Z5802 u38 38) u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u128 Z3244 128),(R Z7086 u99 99),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,(R Z7365 u99 99),(R u65 Z27 65)⟩,⟨(R u88 Z1021 88),(R (R Z4615 u38 38) u102 102),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u103 Z2007 103),Z5496,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2785 u102 102),Z6228,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z183,Z3773,Z7625,Z183⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R Z4831 u72 72),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R u44 Z2243 44),(R Z5598 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2953,(R Z6580 u99 99),Z2953,Z2953⟩⟩,⟨⟨(R u14 Z477 14),(R Z4012 u72 72),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1424,(R Z5236 u96 96),Z1424,Z1424⟩,⟨(R u128 Z2469 128),(R Z5714 u96 96),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3046,Z6842,Z3046,Z3046⟩⟩,⟨⟨Z830,(R Z4378 u96 96),Z830,Z830⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5383 u38 38) u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z5840,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7141 u99 99),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7497,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4688,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5519,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2822,(R Z6368 u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u14 Z255 14),Z3820,(R Z7707 u92 92),(R u14 Z255 14)⟩,⟨Z1322,(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),Z1322,Z1322⟩,⟨(R u45 Z2300 45),(R (R Z5620 u38 38) u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2982,Z6668,Z2982,Z2982⟩⟩,⟨⟨Z530,Z4202,Z530,Z530⟩,⟨(R u93 Z1487 93),(R (R Z5268 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),(R Z5740 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3074 u64 64),Z6899,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z920,Z4454,Z920,Z920⟩,⟨Z1753,Z5412,Z1753,Z1753⟩,⟨Z2659,Z5968,Z2659,Z2659⟩,⟨Z3337,Z7212,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7536 u99 99),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2136,(R (R Z5542 u38 38) u102 102),Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),Z6428,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z317,Z3856,(R Z7737 u99 99),Z317⟩,⟨Z1360,(R (R (R Z4872 u38 38) u72 72) u102 102),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z5658 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,Z6754,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z548 76),Z4262,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5301,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2526 49),Z5773,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R Z6990 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z959,(R (R (R Z4518 u38 38) u96 96) u102 102),Z959,Z959⟩,⟨(R u44 Z1820 44),Z5438,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2675,Z6020,Z2675,Z2675⟩,⟨Z3397,(R Z7248 u99 99),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,Z7324,(R u1 Z10 1)⟩,⟨Z999,(R (R Z4600 u38 38) u102 102),Z999,Z999⟩,⟨Z1860,(R (R Z5476 u38 38) u102 102),Z1860,Z1860⟩,⟨(R Z2757 u38 38),Z6150,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z154,Z3741,Z7593,Z154⟩,⟨Z1186,(R (R (R Z4817 u38 38) u72 72) u102 102),Z1186,Z1186⟩,⟨(R u44 Z2198 44),Z5580,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u49 Z2895 49),Z6538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3895 u72 72),Z7804,(R u1 Z408 1)⟩,⟨(R Z1407 u92 92),(R (R Z5199 u38 38) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2398 45),Z5692,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3031,Z6814,Z3031,Z3031⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4326 u96 96),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1567 29),Z5359,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R (R Z5806 u38 38) u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u128 Z3292 128),Z7093,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,Z7371,(R u65 Z31 65)⟩,⟨(R u88 Z1028 88),(R (R Z4619 u38 38) u102 102),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z2023 103),Z5502,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2791,Z6256,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R (R Z7688 u92 92) u99 99),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R Z4836 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2248 44),(R Z5604 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2961,(R Z6592 u99 99),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4016 u38 38) u72 72) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1437 u12 12),Z5244,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3050,(R Z6850 u99 99),Z3050,Z3050⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4402,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5387 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2626 u99 99),Z5845,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3318,Z7150,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R (R Z7513 u92 92) u99 99),(R u65 Z64 65)⟩,⟨Z1095,Z4698,Z1095,Z1095⟩,⟨(R u103 Z2064 103),Z5525,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2829 103),Z6380,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z270 u38 38),Z3826,(R Z7718 u92 92),(R Z270 u38 38)⟩,⟨Z1329,(R (R Z4857 u72 72) u96 96),Z1329,Z1329⟩,⟨(R u109 Z2313 109),(R (R Z5624 u38 38) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,Z6682,Z2986,Z2986⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4219 u38 38) u102 102),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),Z5275,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),(R Z5746 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3089 128),Z6924,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z927,(R Z4470 u96 96),Z927,Z927⟩,⟨(R Z1760 u102 102),(R (R Z5422 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2663,(R Z5986 u92 92),Z2663,Z2663⟩,⟨Z3351,(R Z7218 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,Z7542,(R u1 Z101 1)⟩,⟨Z1148,(R Z4789 u72 72),Z1148,Z1148⟩,⟨Z2156,(R (R Z5552 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u128 Z2868 128),Z6440,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z340,Z3861,Z7743,Z340⟩,⟨Z1370,(R Z4883 u72 72),Z1370,Z1370⟩,⟨(R u45 Z2330 45),Z5666,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3005,Z6766,Z3005,Z3005⟩⟩,⟨⟨Z555,Z4274,Z555,Z555⟩,⟨(R u29 Z1507 29),Z5309,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z5781,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3196 128),(R Z7007 u99 99),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z969,(R Z4530 u96 96),Z969,Z969⟩,⟨Z1824,(R (R Z5445 u38 38) u102 102),Z1824,Z1824⟩,⟨Z2679,Z6052,Z2679,Z2679⟩,⟨Z3418,(R Z7262 u99 99),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R Z7344 u92 92) u99 99),(R u65 Z19 65)⟩,⟨Z1009,(R (R Z4605 u38 38) u102 102),Z1009,Z1009⟩,⟨(R Z1867 u99 99),(R (R Z5480 u38 38) u102 102),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2769,(R Z6192 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z164,Z3761,(R Z7600 u99 99),Z164⟩,⟨(R u88 Z1231 88),(R Z4822 u72 72),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2209,Z5584,Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6550,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3982 u72 72),Z7835,(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),Z5217,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5699,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3035,(R (R Z6830 u92 92) u99 99),Z3035,Z3035⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4346,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5373 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u128 Z3298 128),(R Z7118 u92 92),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7390,(R u1 Z36 1)⟩,⟨Z1042,Z4660,Z1042,Z1042⟩,⟨(R u103 Z2027 103),Z5507,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2802,Z6276,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7695 u92 92),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z4840 u38 38) u72 72) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2256 44),Z5611,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2967,Z6612,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z501 76),(R Z4028 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1470 29),(R (R Z5249 u38 38) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2492 49),(R Z5732 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3056,(R Z6854 u99 99),Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5398,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2646,Z5855,Z2646,Z2646⟩,⟨Z3323,(R Z7177 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7518 u92 92),(R u65 Z68 65)⟩,⟨(R Z1117 u24 24),Z4710,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2084 45),Z5529,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2833 103),Z6396,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3843,(R Z7723 u92 92),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1350,(R Z4862 u72 72),Z1350,Z1350⟩,⟨(R u109 Z2317 109),Z5636,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z6696,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z539 76),Z4238,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),(R (R Z5280 u38 38) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),(R (R Z5755 u38 38) u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6951,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z933,Z4493,Z933,Z933⟩,⟨Z1785,Z5427,Z1785,Z1785⟩,⟨Z2667,(R Z5994 u99 99),Z2667,Z2667⟩,⟨Z3372,(R Z7238 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z113,Z3668,Z7555,Z113⟩,⟨Z1167,(R Z4798 u72 72),Z1167,Z1167⟩,⟨Z2180,(R (R Z5556 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u128 Z2874 128),(R (R Z6500 u92 92) u99 99),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u103 Z344 103),Z3874,Z7763,(R u103 Z344 103)⟩,⟨Z1381,(R Z4887 u72 72),Z1381,Z1381⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5671,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3012,(R Z6795 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4288,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),Z5330,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),Z5787,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3229,Z7029,Z3229,Z3229⟩⟩,⟨⟨Z980,(R Z4546 u96 96),Z980,Z980⟩,⟨Z1828,(R Z5457 u96 96),Z1828,Z1828⟩,⟨(R u49 Z2688 49),Z6080,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3451,Z7290,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7350 u92 92),(R u65 Z23 65)⟩,⟨(R Z1015 u24 24),(R (R Z4610 u38 38) u102 102),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5491,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2781 u102 102),Z6214,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u76 Z175 76),Z3765,Z7606,(R u76 Z175 76)⟩,⟨(R (R u88 Z1249 88) u96 96),(R Z4826 u72 72),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R Z2238 u108 108),(R (R Z5589 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2939 113),Z6564,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z459,(R Z4002 u72 72),Z459,Z459⟩,⟨Z1417,Z5229,Z1417,Z1417⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5710 u96 96),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3042,(R Z6836 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z758 80),Z4362,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),Z5378,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2590 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u128 Z3307 128),(R Z7128 u99 99),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R Z7492 u99 99),(R u1 Z40 1)⟩,⟨Z1065,Z4680,Z1065,Z1065⟩,⟨Z2047,(R (R Z5512 u38 38) u102 102),Z2047,Z2047⟩,⟨(R Z2812 u39 39),Z6352,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z239 65),Z3814,(R (R Z7701 u92 92) u99 99),(R u65 Z239 65)⟩,⟨Z1309,(R Z4845 u72 72),Z1309,Z1309⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5615,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2975,Z6654,Z2975,Z2975⟩⟩,⟨⟨Z524,(R Z4038 u72 72),Z524,Z524⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5257,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2505 49),(R Z5736 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u44 Z3066 44),Z6871,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z905,Z4442,Z905,Z905⟩,⟨(R Z1734 u38 38),Z5403,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2651,Z5866,Z2651,Z2651⟩,⟨Z3327,Z7205,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3635,Z7523,Z87⟩,⟨(R u88 Z1122 88),Z4730,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2116 109),(R Z5535 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,(R Z6414 u99 99),Z2843,Z2843⟩⟩,⟨⟨Z302,Z3849,(R Z7728 u92 92),Z302⟩,⟨(R Z1356 u92 92),(R Z4867 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),Z5648,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,Z6729,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z544 76),Z4248,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),(R (R Z5284 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R (R Z5759 u38 38) u102 102),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6982 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z942,Z4506,Z942,Z942⟩,⟨Z1789,(R Z5432 u96 96),Z1789,Z1789⟩,⟨Z2671,Z6008,Z2671,Z2671⟩,⟨Z3385,(R Z7243 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3725,(R Z7578 u92 92),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),(R Z4808 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2185 u108 108),Z5568,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u88 Z2879 88),(R Z6514 u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z354,Z3879,(R Z7773 u99 99),Z354⟩,⟨Z1385,(R Z4896 u72 72),Z1385,Z1385⟩,⟨(R u109 Z2361 109),(R (R Z5676 u38 38) u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3020,Z6800,Z3020,Z3020⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4298,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1553,(R (R Z5343 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R Z7059 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z986,(R (R Z4556 u38 38) u102 102),Z986,Z986⟩,⟨(R u44 Z1833 44),(R Z5462 u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),Z6096,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3456,(R Z7311 u99 99),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7318,(R u1 Z4 1)⟩,⟨Z993,(R (R Z4597 u38 38) u102 102),Z993,Z993⟩,⟨(R u44 Z1838 44),Z5472,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2745,(R Z6134 u99 99),Z2745,Z2745⟩⟩,⟨⟨Z147,Z3733,(R Z7585 u92 92),Z147⟩,⟨(R u88 Z1181 88),(R Z4814 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2192 44),Z5576,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u128 (R u88 Z2884 88) 128),(R Z6528 u92 92),(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3884,(R Z7789 u99 99),(R (R Z377 u16 16) u24 24)⟩,⟨Z1403,(R Z4903 u72 72),Z1403,Z1403⟩,⟨(R u45 Z2386 45),Z5689,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3028,(R Z6809 u99 99),Z3028,Z3028⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4314,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),Z5353,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u128 Z3246 128),Z7087,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R Z7366 u99 99),(R u65 Z28 65)⟩,⟨(R u88 Z1022 88),(R (R Z4616 u38 38) u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z2012 103),Z5499,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2786 u102 102),Z6240,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u76 Z187 76),Z3774,Z7627,(R u76 Z187 76)⟩,⟨Z1254,(R Z4833 u72 72),Z1254,Z1254⟩,⟨(R u44 Z2244 44),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2957,(R Z6582 u99 99),Z2957,Z2957⟩⟩,⟨⟨(R u14 Z478 14),(R (R (R Z4013 u38 38) u72 72) u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1426,(R (R Z5238 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u80 Z2470 80),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3047,Z6845,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4381,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5384 u38 38) u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z5841,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z7142 u99 99),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7498,(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z4692,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5520,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2823 103),Z6370,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u14 Z258 14),Z3821,(R Z7708 u92 92),(R u14 Z258 14)⟩,⟨Z1323,(R (R Z4852 u72 72) u96 96),Z1323,Z1323⟩,⟨(R u45 Z2304 45),(R (R Z5621 u38 38) u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2983,Z6674,Z2983,Z2983⟩⟩,⟨⟨Z531,Z4206,Z531,Z531⟩,⟨(R u93 Z1488 93),Z5271,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),(R Z5742 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3079 128),Z6909,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z923,Z4458,Z923,Z923⟩,⟨Z1754,Z5415,Z1754,Z1754⟩,⟨Z2660,Z5976,Z2660,Z2660⟩,⟨Z3339,Z7213,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7537 u99 99),(R u1 Z92 1)⟩,⟨(R u88 Z1135 88),(R Z4786 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z2150 44),Z5544,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6430,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),Z3857,(R Z7738 u99 99),(R Z322 u39 39)⟩,⟨Z1362,(R (R (R Z4873 u38 38) u72 72) u102 102),Z1362,Z1362⟩,⟨(R u109 Z2326 109),(R Z5659 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,(R Z6755 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z550,Z4266,Z550,Z550⟩,⟨(R u29 Z1504 29),Z5302,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),Z5774,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),Z6993,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z960,(R (R (R Z4519 u38 38) u96 96) u102 102),Z960,Z960⟩,⟨Z1821,Z5441,Z1821,Z1821⟩,⟨Z2676,Z6024,Z2676,Z2676⟩,⟨Z3412,Z7255,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,Z7326,(R u1 Z11 1)⟩,⟨Z1003,(R (R Z4602 u38 38) u102 102),Z1003,Z1003⟩,⟨Z1863,(R (R Z5477 u38 38) u102 102),Z1863,Z1863⟩,⟨(R Z2758 u38 38),Z6172,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z160,Z3756,Z7594,Z160⟩,⟨Z1193,(R Z4819 u72 72),Z1193,Z1193⟩,⟨(R u44 Z2199 44),Z5581,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2908 49),Z6540,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3927,Z7805,(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),Z5207,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2409 109),Z5694,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3032,Z6815,Z3032,Z3032⟩⟩,⟨⟨Z724,Z4330,Z724,Z724⟩,⟨(R u29 Z1568 29),Z5360,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),(R (R Z5807 u38 38) u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u128 Z3293 128),(R Z7096 u92 92),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,Z7375,(R u65 Z32 65)⟩,⟨Z1031,(R (R Z4620 u38 38) u102 102),Z1031,Z1031⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5503,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2792,(R Z6260 u99 99),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z200 1),Z3795,(R Z7689 u92 92),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),(R Z4837 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2250 44),(R Z5605 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2962,(R Z6596 u99 99),Z2962,Z2962⟩⟩,⟨⟨Z495,(R Z4021 u72 72),Z495,Z495⟩,⟨(R Z1438 u12 12),Z5245,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3051,(R Z6851 u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4404,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5388 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z5846,Z2628,Z2628⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7514 u92 92),(R u65 Z65 65)⟩,⟨Z1105,Z4700,Z1105,Z1105⟩,⟨Z2073,Z5526,Z2073,Z2073⟩,⟨(R u103 Z2830 103),Z6382,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3829,(R Z7719 u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨Z1330,(R (R Z4858 u72 72) u96 96),Z1330,Z1330⟩,⟨(R u109 Z2314 109),Z5633,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,Z6683,Z2987,Z2987⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4220 u38 38) u102 102),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z5276,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R Z5747 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6930,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z930,(R (R Z4478 u38 38) u102 102),Z930,Z930⟩,⟨(R Z1761 u102 102),Z5424,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2664,(R Z5988 u92 92),Z2664,Z2664⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,Z7543,(R u1 Z102 1)⟩,⟨Z1160,(R (R (R Z4790 u38 38) u72 72) u102 102),Z1160,Z1160⟩,⟨Z2170,(R (R Z5553 u38 38) u102 102),Z2170,Z2170⟩,⟨(R u128 Z2871 128),Z6442,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u103 Z341 103),Z3866,Z7745,(R u103 Z341 103)⟩,⟨Z1375,(R Z4884 u72 72),Z1375,Z1375⟩,⟨(R u45 Z2332 45),Z5667,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3006,(R Z6768 u92 92),Z3006,Z3006⟩⟩,⟨⟨Z556,Z4276,Z556,Z556⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5310,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2531 49),Z5782,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3209,Z7010,Z3209,Z3209⟩⟩,⟨⟨Z970,(R Z4534 u96 96),Z970,Z970⟩,⟨Z1825,Z5447,Z1825,Z1825⟩,⟨Z2680,Z6064,Z2680,Z2680⟩,⟨Z3422,Z7269,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7345 u92 92),(R u65 Z20 65)⟩,⟨(R Z1010 u24 24),(R (R Z4606 u38 38) u102 102),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5488,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2773,Z6196,Z2773,Z2773⟩⟩,⟨⟨(R Z165 u12 12),Z3762,(R Z7601 u99 99),(R Z165 u12 12)⟩,⟨(R u88 Z1234 88),(R Z4823 u72 72),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2231,Z5586,Z2231,Z2231⟩,⟨(R u113 Z2928 113),Z6552,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3986 u72 72),Z7840,(R u65 Z447 65)⟩,⟨Z1412,Z5219,Z1412,Z1412⟩,⟨(R u109 Z2420 109),Z5700,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3037,(R Z6831 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4350,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5375,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2587 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u128 Z3301 128),(R (R Z7119 u92 92) u99 99),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7395,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4662,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5508,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2805,Z6280,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R (R Z7697 u92 92) u99 99),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R Z4842 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2259 44),Z5612,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2969,Z6616,Z2969,Z2969⟩⟩,⟨⟨Z505,(R Z4030 u72 72),Z505,Z505⟩,⟨(R u29 Z1473 29),Z5252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2493 49),(R Z5733 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u44 Z3060 44),Z6857,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z883,Z4422,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5399,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z5859,Z2647,Z2647⟩,⟨Z3324,Z7185,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7519 u92 92),(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),Z4718,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2096 45),Z5530,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2835,(R Z6406 u92 92),Z2835,Z2835⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3845,(R Z7724 u92 92),(R (R Z298 u78 78) u102 102)⟩,⟨Z1353,(R Z4864 u72 72),Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z5644,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2991,Z6704,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z541 76),Z4241,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),(R (R Z5281 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),(R (R Z5756 u38 38) u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6960 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z934,Z4494,Z934,Z934⟩,⟨(R Z1786 u39 39),Z5428,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2668,(R Z5996 u99 99),Z2668,Z2668⟩,⟨Z3373,(R (R Z7239 u92 92) u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z7559,(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R Z4800 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2182,(R (R Z5557 u38 38) u102 102),Z2182,Z2182⟩,⟨(R u128 (R u88 Z2875 88) 128),(R Z6504 u92 92),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R u103 Z345 103),Z3875,(R Z7770 u99 99),(R u103 Z345 103)⟩,⟨Z1382,(R Z4888 u72 72),Z1382,Z1382⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5673 u38 38) u102 102),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3016,Z6796,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z593 76),Z4289,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),Z5340,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),Z5788,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),Z7039,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z983,(R Z4550 u96 96),Z983,Z983⟩,⟨(R u44 Z1829 44),(R Z5459 u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2693 49),Z6082,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3452,Z7307,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R Z7351 u92 92),(R u65 Z24 65)⟩,⟨(R u88 Z1016 88),(R (R Z4611 u38 38) u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5493,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2782,Z6216,Z2782,Z2782⟩⟩,⟨⟨(R u76 Z176 76),Z3767,Z7610,(R u76 Z176 76)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5593,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z2942,(R Z6570 u99 99),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4006 u72 72) u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1418,Z5230,Z1418,Z1418⟩,⟨(R u109 Z2424 109),(R Z5711 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3043,(R Z6837 u92 92),Z3043,Z3043⟩⟩,⟨⟨Z776,Z4366,Z776,Z776⟩,⟨(R (R Z1627 u16 16) u24 24),Z5379,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2591 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u128 Z3311 128),(R Z7137 u99 99),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,Z7493,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4682,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2048,Z5515,Z2048,Z2048⟩,⟨(R u103 Z2816 103),(R Z6360 u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z244,Z3816,(R (R Z7702 u92 92) u99 99),Z244⟩,⟨Z1315,(R Z4846 u72 72),Z1315,Z1315⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5616,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2976,Z6656,Z2976,Z2976⟩⟩,⟨⟨Z525,(R Z4042 u72 72),Z525,Z525⟩,⟨(R u93 Z1484 93),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R Z5737 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3067,Z6876,Z3067,Z3067⟩⟩,⟨⟨Z906,Z4446,Z906,Z906⟩,⟨(R Z1735 u38 38),Z5405,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2652,Z5868,Z2652,Z2652⟩,⟨Z3328,(R Z7206 u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z7531 u99 99),Z88⟩,⟨(R u88 Z1124 88),Z4732,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z2121 109),(R Z5536 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R Z6416 u99 99),Z2846,Z2846⟩⟩,⟨⟨Z305,Z3852,(R Z7730 u92 92),Z305⟩,⟨(R Z1357 u92 92),(R (R (R Z4869 u38 38) u72 72) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),Z5651,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,Z6746,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z545 76),Z4250,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,Z5295,Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R (R Z5760 u38 38) u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,(R (R Z6983 u92 92) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z953,Z4508,Z953,Z953⟩,⟨(R Z1791 u39 39),Z5433,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2672,Z6010,Z2672,Z2672⟩,⟨Z3392,(R Z7244 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R (R Z7579 u92 92) u99 99),(R u65 Z126 65)⟩,⟨(R Z1173 u24 24),(R Z4810 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2186 u108 108),Z5569,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 Z2880 128),(R Z6516 u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z357,Z3880,(R Z7774 u99 99),Z357⟩,⟨Z1386,(R Z4897 u72 72),Z1386,Z1386⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z5677 u38 38) u102 102),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3022,Z6803,Z3022,Z3022⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4300,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z5345,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3237,Z7082,Z3237,Z3237⟩⟩,⟨⟨Z988,Z4564,Z988,Z988⟩,⟨Z1834,(R (R Z5464 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2731,Z6104,Z2731,Z2731⟩,⟨Z3458,Z7312,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7321 u92 92),(R u1 Z5 1)⟩,⟨Z997,(R (R Z4598 u38 38) u102 102),Z997,Z997⟩,⟨Z1856,(R (R Z5474 u38 38) u102 102),Z1856,Z1856⟩,⟨Z2747,(R Z6136 u99 99),Z2747,Z2747⟩⟩,⟨⟨Z148,Z3735,(R Z7586 u92 92),Z148⟩,⟨(R u88 Z1182 88),(R (R Z4815 u72 72) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 Z2193 44),Z5578,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u88 Z2885 88),(R Z6534 u99 99),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3885,(R Z7794 u99 99),(R (R Z378 u16 16) u24 24)⟩,⟨Z1404,Z5196,Z1404,Z1404⟩,⟨(R u45 Z2394 45),Z5690,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3029,Z6810,Z3029,Z3029⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4318,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5354 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2574,(R (R Z5804 u38 38) u102 102),Z2574,Z2574⟩,⟨Z3263,Z7089,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R Z7367 u99 99),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z4617 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u103 Z2013 103),Z5500,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2787,Z6244,Z2787,Z2787⟩⟩,⟨⟨(R Z190 u72 72),Z3783,Z7628,(R Z190 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4834 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2245 44),(R Z5601 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2958,(R Z6584 u99 99),Z2958,Z2958⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4014 u38 38) u72 72) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1428,Z5240,Z1428,Z1428⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3048,Z6846,Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4386 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5385 u38 38) u102 102),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),Z5842,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u128 (R Z3316 u96 96) 128),(R Z7143 u99 99),(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7499,(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),Z4694,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2061 103),(R Z5521 u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2827 103),Z6371,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u14 Z261 14),Z3823,(R Z7709 u92 92),(R u14 Z261 14)⟩,⟨Z1327,(R (R Z4854 u72 72) u96 96),Z1327,Z1327⟩,⟨(R u45 Z2309 45),(R (R Z5622 u38 38) u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2984,Z6678,Z2984,Z2984⟩⟩,⟨⟨Z532,(R Z4210 u96 96),Z532,Z532⟩,⟨(R u93 Z1489 93),Z5273,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z5744 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3080,Z6918,Z3080,Z3080⟩⟩,⟨⟨Z924,Z4462,Z924,Z924⟩,⟨Z1758,Z5416,Z1758,Z1758⟩,⟨Z2661,Z5978,Z2661,Z2661⟩,⟨Z3340,(R Z7216 u92 92),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,Z7540,(R u1 Z99 1)⟩,⟨(R u88 Z1137 88),(R Z4787 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2151 44),Z5545,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6432,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z3858,(R Z7739 u99 99),(R Z323 u39 39)⟩,⟨Z1368,(R (R (R Z4874 u38 38) u72 72) u102 102),Z1368,Z1368⟩,⟨(R u109 Z2328 109),(R Z5660 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3000,Z6761,Z3000,Z3000⟩⟩,⟨⟨Z551,(R Z4269 u96 96),Z551,Z551⟩,⟨(R u29 Z1505 29),Z5305,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z5776,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3183,Z6995,Z3183,Z3183⟩⟩,⟨⟨Z962,(R (R (R Z4520 u38 38) u96 96) u102 102),Z962,Z962⟩,⟨Z1822,Z5442,Z1822,Z1822⟩,⟨Z2677,Z6036,Z2677,Z2677⟩,⟨Z3413,(R Z7257 u99 99),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,Z7327,(R u1 Z14 1)⟩,⟨Z1004,(R (R Z4603 u38 38) u102 102),Z1004,Z1004⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5478 u38 38) u102 102),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2760 u38 38),Z6180,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R Z162 u12 12),Z3758,(R Z7597 u99 99),(R Z162 u12 12)⟩,⟨Z1200,(R Z4820 u72 72),Z1200,Z1200⟩,⟨Z2205,Z5582,Z2205,Z2205⟩,⟨(R u49 Z2913 49),Z6546,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3939 u38 38) u102 102),Z7809,(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5212,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5697,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3033,Z6816,Z3033,Z3033⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4333 u38 38) u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),(R (R Z5808 u38 38) u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u128 Z3295 128),(R Z7098 u99 99),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,Z7385,(R u65 Z34 65)⟩,⟨(R u88 Z1034 88),Z4652,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5504,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2794,Z6272,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z206 1),Z3797,(R Z7691 u92 92),(R u1 Z206 1)⟩,⟨(R u93 Z1287 93),(R (R Z4838 u72 72) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2253 44),(R Z5606 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2964,Z6608,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z499 76),(R Z4024 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1468 29),Z5246,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3052,(R Z6852 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4406,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5389 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2639,Z5849,Z2639,Z2639⟩,⟨Z3320,Z7174,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R Z7516 u92 92),(R u65 Z66 65)⟩,⟨Z1114,Z4702,Z1114,Z1114⟩,⟨(R (R Z2082 u72 72) u102 102),Z5527,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2831,Z6388,Z2831,Z2831⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3830,(R Z7720 u92 92),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1341,(R (R (R Z4859 u38 38) u72 72) u102 102),Z1341,Z1341⟩,⟨(R u109 Z2315 109),Z5634,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2988,Z6684,Z2988,Z2988⟩⟩,⟨⟨(R Z537 u12 12),Z4226,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5278 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R Z5750 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6948 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z931,Z4488,Z931,Z931⟩,⟨Z1762,Z5425,Z1762,Z1762⟩,⟨Z2665,Z5990,Z2665,Z2665⟩,⟨Z3357,Z7224,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,Z7544,(R u1 Z103 1)⟩,⟨Z1161,(R Z4794 u72 72),Z1161,Z1161⟩,⟨Z2171,(R (R Z5554 u38 38) u102 102),Z2171,Z2171⟩,⟨Z2872,Z6444,Z2872,Z2872⟩⟩,⟨⟨(R u103 Z342 103),Z3868,Z7756,(R u103 Z342 103)⟩,⟨Z1376,(R Z4885 u72 72),Z1376,Z1376⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5669,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3009,(R Z6770 u99 99),Z3009,Z3009⟩⟩,⟨⟨Z557,(R (R Z4278 u38 38) u102 102),Z557,Z557⟩,⟨(R u29 Z1509 29),Z5312,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),Z5784,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3211,Z7013,Z3211,Z3211⟩⟩,⟨⟨Z971,(R Z4538 u96 96),Z971,Z971⟩,⟨(R u44 Z1826 44),Z5449,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2682 49),(R Z6068 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3427,Z7280,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7347 u92 92),(R u65 Z21 65)⟩,⟨(R Z1011 u24 24),(R (R Z4607 u38 38) u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5489,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2775,(R Z6200 u99 99),Z2775,Z2775⟩⟩,⟨⟨(R Z166 u12 12),Z3763,(R Z7602 u99 99),(R Z166 u12 12)⟩,⟨(R u88 Z1240 88),(R Z4824 u72 72),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5587 u96 96),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u113 Z2933 113),Z6556,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3989 u72 72),Z7844,(R u65 Z452 65)⟩,⟨Z1414,Z5221,Z1414,Z1414⟩,⟨(R u109 Z2421 109),Z5701,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3038,(R Z6833 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R Z750 u13 13),Z4354,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1593 93),Z5376,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u128 Z3302 128),(R Z7125 u92 92),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7490 u92 92),(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),Z4664,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5509,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2809,Z6284,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R (R Z7699 u92 92) u99 99),(R u65 Z232 65)⟩,⟨Z1304,(R Z4843 u72 72),Z1304,Z1304⟩,⟨(R u44 Z2263 44),Z5613,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2970,Z6620,Z2970,Z2970⟩⟩,⟨⟨(R Z510 u78 78),(R Z4032 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1474 29),Z5253,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2496 49),(R Z5734 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3061,Z6860,Z3061,Z3061⟩⟩,⟨⟨Z898,(R Z4426 u96 96),Z898,Z898⟩,⟨Z1712,Z5400,Z1712,Z1712⟩,⟨Z2649,Z5861,Z2649,Z2649⟩,⟨Z3325,Z7202,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R Z7520 u92 92),(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),Z4722,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2110 109),Z5531,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,(R Z6408 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3847,(R Z7725 u92 92),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1354 u92 92),(R Z4865 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),Z5645,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2992,(R Z6722 u99 99),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z542 76),Z4242,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),(R (R Z5282 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R (R Z5757 u38 38) u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6963,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,Z4498,Z936,Z936⟩,⟨(R Z1787 u39 39),Z5429,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2669,Z6000,Z2669,Z2669⟩,⟨Z3375,(R Z7240 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,Z7561,(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z4804 u38 38) u72 72) u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2183 u108 108),(R (R Z5558 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u88 Z2876 88),(R Z6510 u92 92),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u103 Z346 103),Z3876,(R Z7771 u99 99),(R u103 Z346 103)⟩,⟨Z1383,(R Z4891 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2356 109),(R (R Z5674 u38 38) u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3018,(R Z6797 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4292,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),(R Z5341 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3233 u64 64),(R Z7044 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z984,(R (R Z4553 u38 38) u102 102),Z984,Z984⟩,⟨Z1830,(R Z5460 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2694 49),Z6084,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3454,(R Z7309 u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R Z7362 u99 99),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z4612 u38 38) u102 102),Z1018,Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5494,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u102 102),Z6220,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u76 Z181 76),Z3769,Z7619,(R u76 Z181 76)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z4828 u72 72),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5594,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z2946,(R Z6572 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z466 14),(R Z4009 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1420,Z5234,Z1420,Z1420⟩,⟨Z2435,(R Z5712 u96 96),Z2435,Z2435⟩,⟨Z3044,(R Z6839 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4370,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5380,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z7139 u99 99),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7495,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z4684,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2049,Z5516,Z2049,Z2049⟩,⟨(R u103 Z2819 103),Z6364,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z247,Z3817,(R (R Z7703 u92 92) u99 99),Z247⟩,⟨Z1317,(R Z4847 u72 72),Z1317,Z1317⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5618 u38 38) u102 102),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2978,Z6660,Z2978,Z2978⟩⟩,⟨⟨Z528,(R Z4046 u72 72),Z528,Z528⟩,⟨(R u93 Z1485 93),(R Z5262 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R Z5738 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u44 Z3068 44),Z6879,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z907,Z4450,Z907,Z907⟩,⟨Z1736,Z5409,Z1736,Z1736⟩,⟨Z2653,Z5935,Z2653,Z2653⟩,⟨Z3333,Z7207,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7533 u99 99),(R u1 Z89 1)⟩,⟨(R u88 Z1132 88),(R Z4771 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2122 109),(R Z5537 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z6420,Z2852,Z2852⟩⟩,⟨⟨Z308,Z3854,(R Z7733 u99 99),Z308⟩,⟨Z1358,(R (R (R Z4870 u38 38) u72 72) u102 102),Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2996,Z6751,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z546 76),Z4254,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),Z5296,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z5769,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3175,(R Z6984 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z954,Z4510,Z954,Z954⟩,⟨Z1818,(R (R Z5434 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2673,Z6012,Z2673,Z2673⟩,⟨Z3393,(R Z7245 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R Z7580 u92 92),(R u65 Z128 65)⟩,⟨(R u88 Z1175 88),(R Z4811 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2187,Z5571,Z2187,Z2187⟩,⟨(R u128 (R u88 Z2881 88) 128),(R Z6520 u92 92),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨Z360,Z3881,(R Z7783 u99 99),Z360⟩,⟨Z1400,(R Z4899 u72 72),Z1400,Z1400⟩,⟨Z2382,(R (R Z5678 u38 38) u102 102),Z2382,Z2382⟩,⟨Z3023,Z6804,Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4302,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z5347,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),(R (R Z5800 u38 38) u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u128 Z3242 128),(R Z7084 u92 92),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z989,Z4568,Z989,Z989⟩,⟨(R u44 Z1835 44),Z5466,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,Z6108,Z2734,Z2734⟩,⟨Z3460,Z7314,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R Z7323 u99 99),(R u1 Z9 1)⟩,⟨Z998,(R (R Z4599 u38 38) u102 102),Z998,Z998⟩,⟨Z1857,(R (R Z5475 u38 38) u102 102),Z1857,Z1857⟩,⟨Z2749,Z6148,Z2749,Z2749⟩⟩,⟨⟨Z153,Z3739,(R Z7588 u99 99),Z153⟩,⟨(R u88 Z1184 88),(R Z4816 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z2197 44),Z5579,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u128 (R u88 Z2886 88) 128),(R Z6536 u99 99),(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3886,Z7803,(R (R Z379 u16 16) u24 24)⟩,⟨Z1406,Z5198,Z1406,Z1406⟩,⟨(R u45 Z2395 45),Z5691,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3030,Z6812,Z3030,Z3030⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4322,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1566 29),Z5358,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R (R Z5805 u38 38) u102 102),Z2575,Z2575⟩,⟨(R u128 Z3291 128),Z7092,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z7368 u99 99),(R u65 Z30 65)⟩,⟨(R u88 Z1027 88),(R (R Z4618 u38 38) u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u103 Z2019 103),Z5501,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2789,(R Z6252 u92 92),Z2789,Z2789⟩⟩,⟨⟨Z194,Z3793,Z7630,Z194⟩,⟨Z1278,(R Z4835 u72 72),Z1278,Z1278⟩,⟨(R u44 Z2247 44),(R Z5603 u96 96),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2959,(R Z6588 u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4015 u38 38) u72 72) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1431,Z5243,Z1431,Z1431⟩,⟨(R u80 Z2476 80),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3049,(R Z6848 u99 99),Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4388 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5386 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z5844,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R Z7512 u92 92),(R u65 Z63 65)⟩,⟨Z1091,Z4696,Z1091,Z1091⟩,⟨(R u103 Z2062 103),(R (R Z5523 u38 38) u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2828,Z6372,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z264 14),Z3824,(R Z7710 u92 92),(R u14 Z264 14)⟩,⟨Z1328,(R (R Z4856 u72 72) u96 96),Z1328,Z1328⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5623 u38 38) u102 102),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2985,Z6680,Z2985,Z2985⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4218 u38 38) u102 102),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),Z5274,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z5745 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3083 128),(R Z6923 u99 99),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z926,Z4466,Z926,Z926⟩,⟨(R Z1759 u102 102),Z5418,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2662,Z5980,Z2662,Z2662⟩,⟨Z3347,Z7217,Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,Z7541,(R u1 Z100 1)⟩,⟨Z1146,(R (R Z4788 u72 72) u96 96),Z1146,Z1146⟩,⟨(R u44 Z2152 44),Z5546,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2867,Z6436,Z2867,Z2867⟩⟩,⟨⟨(R Z326 u39 39),Z3860,Z7742,(R Z326 u39 39)⟩,⟨Z1369,(R (R (R Z4875 u38 38) u72 72) u102 102),Z1369,Z1369⟩,⟨Z2329,(R (R Z5663 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3004,Z6762,Z3004,Z3004⟩⟩,⟨⟨Z554,(R Z4270 u96 96),Z554,Z554⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5306,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2529 49),Z5777,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3195 128),(R Z7001 u99 99),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z967,(R Z4528 u96 96),Z967,Z967⟩,⟨(R u44 Z1823 44),(R Z5443 u96 96),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2678,Z6048,Z2678,Z2678⟩,⟨Z3417,(R Z7259 u99 99),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7343 u92 92),(R u1 Z18 1)⟩,⟨Z1005,(R (R Z4604 u38 38) u102 102),Z1005,Z1005⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5479 u38 38) u102 102),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2764,Z6184,Z2764,Z2764⟩⟩,⟨⟨(R Z163 u12 12),Z3759,(R Z7599 u99 99),(R Z163 u12 12)⟩,⟨(R u88 Z1228 88),(R Z4821 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2208,Z5583,Z2208,Z2208⟩,⟨(R u113 Z2921 113),Z6548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3963,Z7810,(R u65 Z441 65)⟩,⟨(R Z1410 u92 92),(R (R Z5213 u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2411 109),Z5698,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3034,(R Z6829 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4334 u38 38) u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R Z5368 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),(R (R Z5809 u38 38) u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u128 Z3296 128),Z7105,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z7386,Z35⟩,⟨(R Z1039 u92 92),Z4656,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5506,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2796,Z6274,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z207 1),Z3799,(R Z7694 u92 92),(R u1 Z207 1)⟩,⟨(R u93 Z1292 93),(R Z4839 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2254 44),Z5610,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2965,Z6610,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z500 76),(R Z4026 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1469 29),Z5248,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u44 Z3055 44),(R Z6853 u99 99),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4414,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5397,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z5851,Z2645,Z2645⟩,⟨Z3321,Z7175,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R Z7517 u92 92),(R u65 Z67 65)⟩,⟨(R Z1116 u24 24),Z4706,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2083,Z5528,Z2083,Z2083⟩,⟨(R u103 Z2832 103),Z6392,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3842,(R Z7721 u92 92),(R (R Z296 u72 72) u102 102)⟩,⟨Z1342,(R Z4861 u72 72),Z1342,Z1342⟩,⟨(R u109 Z2316 109),Z5635,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z6692,Z2989,Z2989⟩⟩,⟨⟨Z538,Z4230,Z538,Z538⟩,⟨(R u93 Z1494 93),(R (R Z5279 u38 38) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R (R Z5754 u38 38) u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6950 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z932,Z4490,Z932,Z932⟩,⟨(R Z1763 u102 102),Z5426,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2666,Z5992,Z2666,Z2666⟩,⟨Z3359,Z7225,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,Z7554,(R u1 Z104 1)⟩,⟨Z1165,(R Z4795 u72 72),Z1165,Z1165⟩,⟨Z2179,(R (R Z5555 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u88 Z2873 88),(R Z6496 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z343,Z3873,Z7761,Z343⟩,⟨Z1380,(R Z4886 u72 72),Z1380,Z1380⟩,⟨(R u45 Z2335 45),Z5670,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3011,Z6793,Z3011,Z3011⟩⟩,⟨⟨Z564,(R (R Z4280 u38 38) u102 102),Z564,Z564⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5328,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2548,Z5786,Z2548,Z2548⟩,⟨Z3228,Z7014,Z3228,Z3228⟩⟩,⟨⟨Z979,(R Z4542 u96 96),Z979,Z979⟩,⟨(R u44 Z1827 44),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2687 49),Z6072,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3430,Z7285,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R Z7348 u92 92),(R u65 Z22 65)⟩,⟨(R Z1014 u24 24),(R (R Z4608 u38 38) u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1870 u108 108),Z5490,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2778,Z6212,Z2778,Z2778⟩⟩,⟨⟨(R Z167 u12 12),Z3764,(R Z7603 u99 99),(R Z167 u12 12)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z4825 u72 72),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5588,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u113 Z2934 113),Z6560,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,(R Z3998 u72 72),Z7846,Z455⟩,⟨Z1415,(R (R Z5226 u38 38) u102 102),Z1415,Z1415⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3041,(R Z6835 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z755 80),Z4358,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),Z5377,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2589 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u128 Z3304 128),(R Z7126 u92 92),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,Z7491,(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z4666,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2030,Z5511,Z2030,Z2030⟩,⟨(R Z2810 u39 39),Z6288,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R (R Z7700 u92 92) u99 99),(R u65 Z233 65)⟩,⟨Z1307,(R Z4844 u72 72),Z1307,Z1307⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5614,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2972,Z6624,Z2972,Z2972⟩⟩,⟨⟨Z512,(R Z4034 u72 72),Z512,Z512⟩,⟨(R u29 Z1477 29),Z5256,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),(R Z5735 u96 96),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u44 Z3062 44),Z6861,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z904,(R (R Z4434 u38 38) u102 102),Z904,Z904⟩,⟨(R Z1733 u38 38),Z5401,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2650,Z5865,Z2650,Z2650⟩,⟨Z3326,(R Z7204 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7522 u99 99),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),Z4726,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6412,Z2841,Z2841⟩⟩,⟨⟨Z300,Z3848,(R Z7727 u92 92),Z300⟩,⟨(R Z1355 u92 92),(R Z4866 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),Z5646,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,Z6723,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z543 76),Z4246,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),(R (R Z5283 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),(R (R Z5758 u38 38) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6969,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z941,Z4502,Z941,Z941⟩,⟨(R Z1788 u39 39),Z5430,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2670,Z6006,Z2670,Z2670⟩,⟨Z3382,(R Z7242 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,Z7564,(R u65 Z117 65)⟩,⟨(R Z1171 u24 24),(R Z4806 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2184 u108 108),Z5567,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 Z2877 128),(R Z6512 u92 92),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z347 u72 72),Z3878,(R Z7772 u99 99),(R Z347 u72 72)⟩,⟨Z1384,(R Z4895 u72 72),Z1384,Z1384⟩,⟨(R u109 Z2358 109),(R (R Z5675 u38 38) u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3019,Z6798,Z3019,Z3019⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4295,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5342,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2552 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),Z7054,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z985,(R (R Z4554 u38 38) u102 102),Z985,Z985⟩,⟨(R u44 Z1832 44),(R Z5461 u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),Z6092,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3455,Z7310,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R Z7364 u99 99),(R u65 Z26 65)⟩,⟨Z1019,(R (R Z4614 u38 38) u102 102),Z1019,Z1019⟩,⟨(R u109 Z1917 109),Z5495,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2784 u102 102),Z6224,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u76 Z182 76),Z3771,Z7620,(R u76 Z182 76)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R (R Z4829 u38 38) u72 72) u102 102),(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R Z2241 u99 99),Z5595,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2947,(R Z6578 u99 99),Z2947,Z2947⟩⟩,⟨⟨(R u14 Z476 14),(R Z4010 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1422,Z5235,Z1422,Z1422⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5713 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3045,Z6840,Z3045,Z3045⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4374,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5381,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z5839,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u128 (R Z3313 u96 96) 128),(R Z7140 u99 99),(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z7496,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4686,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2050,Z5517,Z2050,Z2050⟩,⟨(R u103 Z2821 103),(R Z6366 u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u14 Z249 14),Z3818,(R Z7706 u92 92),(R u14 Z249 14)⟩,⟨Z1321,(R Z4848 u72 72),Z1321,Z1321⟩,⟨(R u45 Z2297 45),(R (R Z5619 u38 38) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z6664,Z2979,Z2979⟩⟩,⟨⟨Z529,Z4194,Z529,Z529⟩,⟨(R u93 Z1486 93),(R Z5267 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),(R Z5739 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u44 Z3072 44),Z6881,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z908,Z4452,Z908,Z908⟩,⟨Z1752,Z5411,Z1752,Z1752⟩,⟨Z2654,Z5964,Z2654,Z2654⟩,⟨Z3335,Z7209,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7534 u99 99),(R u1 Z90 1)⟩,⟨(R u88 Z1133 88),(R Z4774 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2133,(R Z5539 u96 96),Z2133,Z2133⟩,⟨(R (R Z2862 u24 24) u64 64),Z6426,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z314,Z3855,(R Z7735 u99 99),Z314⟩,⟨(R Z1359 u92 92),(R (R (R Z4871 u38 38) u72 72) u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2324 109),(R Z5656 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2997,(R Z6753 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z547 76),Z4258,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5299,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z5771,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3180 u64 64),(R Z6986 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z955,(R (R (R Z4517 u38 38) u96 96) u102 102),Z955,Z955⟩,⟨Z1819,Z5436,Z1819,Z1819⟩,⟨Z2674,Z6016,Z2674,Z2674⟩,⟨Z3395,(R Z7246 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3730,(R Z7582 u92 92),(R Z139 u99 99)⟩,⟨(R u88 Z1179 88),(R Z4812 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2188 u108 108),Z5573,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u88 Z2882 88),(R Z6524 u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z366,Z3882,(R Z7784 u99 99),Z366⟩,⟨Z1401,(R Z4900 u72 72),Z1401,Z1401⟩,⟨(R u45 Z2383 45),(R (R Z5679 u38 38) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3024,(R Z6807 u92 92),Z3024,Z3024⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4304,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5349,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),(R (R Z5801 u38 38) u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u128 Z3243 128),Z7085,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z991,(R (R Z4595 u38 38) u102 102),Z991,Z991⟩,⟨(R u44 Z1836 44),Z5469,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2736,Z6120,Z2736,Z2736⟩,⟨Z3462,Z7315,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33479 ok33479)
