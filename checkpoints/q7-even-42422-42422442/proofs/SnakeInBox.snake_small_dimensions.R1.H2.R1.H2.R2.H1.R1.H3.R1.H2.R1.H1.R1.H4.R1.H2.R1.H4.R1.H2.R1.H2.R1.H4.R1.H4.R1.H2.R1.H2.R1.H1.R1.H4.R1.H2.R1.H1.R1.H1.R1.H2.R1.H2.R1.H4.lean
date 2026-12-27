import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s33460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490654584856) (lf 8560172045895129923620) (lf 57349)) (node (lf 59926403915789) (lf 7527046286976412385308) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 698139315632504846) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370664) (lf 792724803009429512) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 110511187370119) (lf 14362894422) (lf 1062963874422947908) (lf 110511187370119)) (node (lf 134702322573461) (lf 105565196386356) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 140747891458070) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040507) (lf 936838891842076684) (lf 1040507) (lf 1040507))) (node (node (lf 46732801155093) (lf 954873085252239432) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362575917) (lf 9371846803936382615596) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 107763951951940) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 9076536755975767752724) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736280076) (lf 7084324427007554584600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 9371909865326282195008) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 140754334613612) (lf 16040927463) (lf 16040927463)) (node (lf 3277145) (lf 1107975676205760544) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 13087506460) (lf 1153049058962374692) (lf 1335443)) (node (lf 8707709976289488486564) (lf 7896026204447548293148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449665551) (lf 1130534357884059662) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 140749300629512) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 900827139401121836) (lf 1153049061244076102) (lf 1155085)) (node (lf 16577388723) (lf 109964048269376) (lf 16577388723) (lf 16577388723)) (node (lf 1549291054145634328) (lf 138004279394336) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445872513899808129212) (lf 7305577264003856629774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117108525670533) (lf 963886874261880867) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 9371846805035894243374) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 17181311131) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457321) (lf 96767089836054) (lf 3457321) (lf 3457321))) (node (node (lf 6510092321) (lf 7822230218754297856024) (lf 6510092321) (lf 6510092321)) (node (lf 127007083520135) (lf 698134917183275016) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976939) (lf 1152998479547695112) (lf 7449976939) (lf 7449976939)) (node (lf 3260771) (lf 130853695766560) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10000375941) (lf 1008895937198424092) (lf 8707908129171172032550) (lf 10000375941)) (node (lf 105015240155279) (lf 9298077833243826683932) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1130531059751780372) (lf 14430134419) (lf 14430134419)) (node (lf 9298262528114529304756) (lf 140751448113160) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 918828891447050372) (lf 954862087988478004) (lf 1153052362329145452) (lf 918828891447050372)) (node (lf 1581237) (lf 138552156323916) (lf 1581237) (lf 1581237)) (node (lf 2056415) (lf 882795697320525860) (lf 2056415) (lf 2056415)) (node (lf 141304359002305) (lf 936838891976294414) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 118209782161559) (lf 1135030264486920288) (lf 118209782161559) (lf 118209782161559)) (node (lf 1144019871287656622) (lf 7822338320538517733428) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925283) (lf 138002669551686) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 1153011674626949142) (lf 3424567) (lf 3424567))) (node (node (lf 1026919682161262724) (lf 7822320290746845429784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 891797947497889800) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 1153002877594271752) (lf 8389500973) (lf 8389500973)) (node (lf 3277175) (lf 127557308317728) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 130855843790958) (lf 9597689991)) (node (lf 3691421747) (lf 116559775957036) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 96767426347030) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 8781289767206029213708) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214699017) (lf 918841539252813888) (lf 2214699017) (lf 2214699017)) (node (lf 1548459) (lf 7527082324569524437036) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 138000521805862) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 1153052356020912142) (lf 3293443) (lf 3293443))) (node (node (lf 2214797321) (lf 9297861658262689251352) (lf 2214797321) (lf 2214797321)) (node (lf 1597507) (lf 9298077847537477845046) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 138005219770486) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 1153030366324899862) (lf 3162439) (lf 3162439))) (node (node (lf 7046750245) (lf 9298167903037351002136) (lf 7046750245) (lf 7046750245)) (node (lf 1044949476249731208) (lf 698136016963354636) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 882780298318970888) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 792724804888477732) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 954846689523949592) (lf 8560181053094384680996) (lf 1106053)) (node (lf 97318390292645) (lf 9371720694350722990108) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 747682759824424974) (lf 114912724033677) (lf 114912724033677)) (node (lf 24696963176) (lf 8707610875103090622472) (lf 24696963176) (lf 24696963176))) (node (node (lf 109960357789828) (lf 15033983072) (lf 8781695121958818873412) (lf 109960357789828)) (node (lf 12148056213) (lf 117659824472116) (lf 12148056213) (lf 12148056213)) (node (lf 1108007568553853078) (lf 91269867290656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 114361021595660) (lf 2056427) (lf 2056427))) (node (node (lf 83418980840614172431630340) (lf 1144024264971190339) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074909) (lf 9298077842039919706156) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 13960085659) (lf 15101321431) (lf 15101321431)) (node (lf 3391773) (lf 1044931880506163220) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873428) (lf 7895981166252251250712) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747289221) (lf 7896161336625625464904) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 114360349671456) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 878297595318222876) (lf 1153055656032239652) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 7527136358968959959068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504262754990080014) (lf 698140415546802196) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 13724936101522781798484) (lf 8707745983091911983112) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5167620109) (lf 954870334929666092) (lf 9076897071433748742214) (lf 5167620109)) (node (lf 12282290327) (lf 123158187999296) (lf 12282290327) (lf 12282290327)) (node (lf 778333) (lf 138004682096672) (lf 778333) (lf 778333)) (node (lf 14093884496544902398014) (lf 9076473702282449567758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7822122132367603810436) (lf 1008922871206674499) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592311) (lf 9371909855430677545006) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 138002669535300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 1044917583901622294) (lf 3391789) (lf 3391789))) (node (node (lf 1351843) (lf 9371756720948718764056) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 698140414741495816) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 792711608869699592) (lf 15906726059) (lf 15906726059)) (node (lf 3408241) (lf 891820483057057824) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221666949) (lf 1135014318951071772) (lf 9003074048749571244070) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 9298113862040845713436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852433477) (lf 1130534358286712852) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386390102) (lf 9076842994153359736840) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1171471) (lf 1008913530995081268) (lf 1153056760509939822) (lf 1171471)) (node (lf 516157) (lf 138552693194836) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 114360216412196) (lf 1728667) (lf 1728667)) (node (lf 17249050849) (lf 8560036925811680657422) (lf 17249050849) (lf 17249050849))) (node (node (lf 963853893275631750) (lf 1144052856904466556) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1441187619047702560) (lf 7896161325630509187124) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315726437) (lf 1130533262130511942) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 9076545764274534137878) (lf 3375425) (lf 3375425))) (node (node (lf 3691307015) (lf 7822338305145354944536) (lf 3691307015) (lf 3691307015)) (node (lf 110514274869385) (lf 1044920334828765192) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 792716006916276232) (lf 139104127639725) (lf 139104127639725)) (node (lf 3187075) (lf 135253889826848) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 140753059053672) (lf 10134610055)) (node (lf 12282388627) (lf 139649520484396) (lf 12282388627) (lf 12282388627)) (node (lf 5839151175) (lf 891797948437413910) (lf 5839151175) (lf 5839151175)) (node (lf 17249001717) (lf 7305586270103599759372) (lf 17249001717) (lf 17249001717))) (node (node (lf 149535728959496) (lf 963875879145439267) (lf 149535728959496) (lf 149535728959496)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 1130512369261789222) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 738671705165398036) (lf 3416479) (lf 3416479))) (node (node (lf 10268893321) (lf 98966247473176) (lf 10268893321) (lf 10268893321)) (node (lf 680003) (lf 7822320312737077985344) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1099005862830047336) (lf 16443547813) (lf 16443547813)) (node (lf 3391821) (lf 9076843001849941131286) (lf 3391821) (lf 3391821))) (node (node (lf 162734700544008) (lf 95667980976156) (lf 162734700544008) (lf 162734700544008)) (node (lf 1053954476615417994) (lf 747682759690207244) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735087) (lf 1062924286098145288) (lf 8523735087) (lf 8523735087)) (node (lf 116561319460899) (lf 9002758795676143108132) (lf 116561319460899) (lf 116561319460899))))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1062963872275464228) (lf 1597573)) (node (lf 97318390243469) (lf 7084360458003596869660) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1130512367651176462) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896979) (lf 882802293115224072) (lf 7986896979) (lf 7986896979))) (node (node (lf 1006739467) (lf 17046986878) (lf 1153055658179723332) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 105565330604086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167513) (lf 107756703186971) (lf 5839167513) (lf 5839167513)) (node (lf 14020088513050675216444) (lf 1153030365653811212) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99516339626131) (lf 963882483530252364) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 8265105209906579554348) (lf 8389107741) (lf 8389107741)) (node (lf 6510321697) (lf 129754184507500) (lf 6510321697) (lf 6510321697)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845))) (node (node (lf 35736342732825) (lf 7379481339386699038744) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670170696942895236) (lf 8265096220299510841420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 140753998405750) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 1098969576328445984) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 878307490923020316) (lf 1062946280223637542) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 9298023790048298139676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15034097868) (lf 747682760227078164) (lf 15034097868) (lf 15034097868)) (node (lf 16443662549) (lf 936857583271591944) (lf 16443662549) (lf 16443662549))) (node (node (lf 112710479093899) (lf 1144021519279570988) (lf 1108015264664830060) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 17180131355) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358887615) (lf 114358739009550) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7822230220957885309060) (lf 1144030864524427348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523341879) (lf 7527136372163099492404) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 1130533261996294212) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 1107967979624333334) (lf 3359023) (lf 3359023))) (node (node (lf 1351717) (lf 9297978751853001097240) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 738675560167014408) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 5534689829625983565832) (lf 1941613) (lf 1941613)) (node (lf 3178869) (lf 1098986069003108384) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2617319431) (lf 11544059948) (lf 1044942877501489220) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 9298167905236374257692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 1130538756333289492) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086115580952630) (lf 1153051256106614792) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 9597698182) (lf 864791194952532022) (lf 9597698182) (lf 9597698182)) (node (lf 516147) (lf 139652339056726) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1062939682415673380) (lf 1810525) (lf 1810525)) (node (lf 1157564759124213952) (lf 140749300678670) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 963870385950048390) (lf 6641530511643681980440) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575601) (lf 9371909858729212428340) (lf 12953575601) (lf 12953575601)) (node (lf 7315693637) (lf 140750777180230) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 140749300744214) (lf 3506497) (lf 3506497))) (node (node (lf 100617059360903) (lf 9371864807339775852568) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035269) (lf 1071941932593037320) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307497500845) (lf 8559964864919107715080) (lf 130307497500845) (lf 130307497500845)) (node (lf 3416479) (lf 140753058463776) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 13691543628) (lf 140753864360052) (lf 13355901063)) (node (lf 64324987412501) (lf 109962840309806) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839052823) (lf 1062934734277804054) (lf 5839052823) (lf 5839052823)) (node (lf 2105591) (lf 738667307118886924) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 1008913531800387648) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 7379562415175108132908) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 1130531060959739942) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 1062930883167911956) (lf 3383707) (lf 3383707))) (node (node (lf 1286299) (lf 112160387203096) (lf 1286299) (lf 1286299)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 140753058881640) (lf 7449944167) (lf 7449944167)) (node (lf 3539277) (lf 1153055655092715542) (lf 3539277) (lf 3539277))) (node (node (lf 11745468587) (lf 109961632350236) (lf 11745468587) (lf 11745468587)) (node (lf 12249052438445024641036) (lf 138002669076492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203773485231) (lf 792723703497785352) (lf 140203773485231) (lf 140203773485231)) (node (lf 10201096216) (lf 114361021792292) (lf 10201096216) (lf 10201096216))))) (node (node (node (node (lf 1597575) (lf 1143997876692082712) (lf 140751448342564) (lf 1597575)) (node (lf 130304007577741) (lf 8264952078723155656732) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 1130531059349127182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 1062946278210371592) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 810742501865848876) (lf 140751448621126) (lf 11476787339)) (node (lf 11437512784544503578662) (lf 117659958689846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510256201) (lf 138001997414432) (lf 6510256201) (lf 6510256201)) (node (lf 139104664527037) (lf 9076861010750892507148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117108525703317) (lf 1135019264605519939) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980123837) (lf 7896026214343152943150) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 134152231018612) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 1153051256911921172) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 9371729699350954491928) (lf 53330676293661) (lf 53330676293661)) (node (lf 6912794631) (lf 9372081008709192351820) (lf 6912794631) (lf 6912794631)) (node (lf 15638257865) (lf 792710509358055432) (lf 15638257865) (lf 15638257865)) (node (lf 3514795) (lf 108863462883360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 918841536836894748) (lf 8560172046994641551398) (lf 9463472261)) (node (lf 131403519221931) (lf 9371846795140289593372) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430150867) (lf 1130511268542185492) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 9002902895471056437256) (lf 16980549813) (lf 16980549813))) (node (node (lf 112711552835717) (lf 1144009973803499566) (lf 9076861061328427384936) (lf 112711552835717)) (node (lf 12953510041) (lf 139651399532616) (lf 12953510041) (lf 12953510041)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 1107963581577822222) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84023517546404981246148614) (lf 1135024766928781398) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114341567) (lf 9298023803242437673012) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 1107993270875504708) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 7305649325995941199894) (lf 3391797) (lf 3391797))) (node (node (lf 125906229502117) (lf 7896071238244798824472) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 96767426232328) (lf 4899528713) (lf 4899528713)) (node (lf 8389501029) (lf 936830095480487944) (lf 8389501029) (lf 8389501029)) (node (lf 3342709) (lf 1044943972181000224) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4764852231) (lf 13087653934) (lf 1107994371796418630) (lf 4764852231)) (node (lf 105564995961004) (lf 100067101294636) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704470204565) (lf 137998775877654) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1153056753664835592) (lf 17114783975) (lf 17114783975))) (node (node (lf 95667109314694) (lf 1144021519950659638) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 9297942734051098345516) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 1130538757407031332) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 140751448162318) (lf 3219847) (lf 3219847))) (node (node (lf 2214797335) (lf 7526974227183351070744) (lf 2214797335) (lf 2214797335)) (node (lf 17248559293) (lf 7822284278442500816950) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 129756331991148) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 936857584211116054) (lf 3195205) (lf 3195205))) (node (node (lf 1035923583015338118) (lf 9371900836136794882072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249747652) (lf 1107970729612066824) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1067481769849749676) (lf 1153003977105915912) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3539325) (lf 1108016358136594464) (lf 3539325) (lf 3539325)))) (node (node (node (lf 204809) (lf 14227767363) (lf 8781541999571487998020) (lf 204809)) (node (lf 11363716799950764785684) (lf 123156980039726) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116164807) (lf 1098963531296833558) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007273) (lf 1071933684510359564) (lf 2007273) (lf 2007273))) (node (node (lf 1220629) (lf 1144019866924638272) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 8265006130714777223212) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 1098969578946330662) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 140747420729364) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 138548666662936) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1099008061853302892) (lf 7986864231) (lf 7986864231)) (node (lf 3490127) (lf 891802890870751264) (lf 3490127) (lf 3490127))) (node (node (lf 15772016811) (lf 123155772080156) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601103884) (lf 1130533258238197772) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131407344877742) (lf 8707601867903835865096) (lf 131407344877742) (lf 131407344877742)) (node (lf 810737553325326360) (lf 1098975077108449316) (lf 810737553325326360) (lf 810737553325326360)))))) (node (node (node (node (node (lf 155653) (lf 900809545872900120) (lf 8707745998485074772004) (lf 155653)) (node (lf 11068532857727317475340) (lf 7822194192156302082076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871693) (lf 698140415144149006) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317522370664) (lf 7305658325498614562824) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 110511187370117) (lf 15033172003) (lf 1098992671441977412) (lf 110511187370117)) (node (lf 12685058213) (lf 109963242962996) (lf 12685058213) (lf 12685058213)) (node (lf 999917328870719638) (lf 140754333909014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072827) (lf 8707601870102859120652) (lf 2072827) (lf 2072827))) (node (node (lf 29139004465157) (lf 963880282359513160) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 138001864065092) (lf 778327) (lf 778327)) (node (lf 3326231) (lf 792724803814735892) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663780156267462668) (lf 7379472332187444281368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 9298167925027583557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 1099009161364930670) (lf 16577798375) (lf 16577798375)) (node (lf 3293529) (lf 140748494503968) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597587) (lf 774708756574732316) (lf 9003074047650059616292) (lf 1597587)) (node (lf 8707655931444491223180) (lf 8264961085922410414108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1504262754990112838) (lf 1098963530759962638) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 68727329415221) (lf 7305793433487435923464) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1946263563) (lf 918828892922937388) (lf 9076861042636729712710) (lf 1946263563)) (node (lf 12819292327) (lf 112163071557696) (lf 12819292327) (lf 12819292327)) (node (lf 1549285556453179416) (lf 129752774836256) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9335178535360133824700) (lf 8781316789903305113614) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117110136348821) (lf 963886874261880899) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 8265060175009817395246) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652176) (lf 17181925552) (lf 140752589652176) (lf 140752589652176)) (node (lf 3162411) (lf 882787994900365334) (lf 3162411) (lf 3162411))) (node (node (lf 303139) (lf 7896017195049270280216) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 698136016694919176) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 5534662808028219293704) (lf 7315742763) (lf 7315742763)) (node (lf 3309923) (lf 134152230699040) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074117765) (lf 1008913529384468508) (lf 9003056034351061729318) (lf 11074117765)) (node (lf 131404458762415) (lf 9371864809538799108124) (lf 131404458762415) (lf 131404458762415)) (node (lf 8929188018558074372242) (lf 1062934734143586324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 918828892453707914) (lf 954870335466537012) (lf 9076897092324469669996) (lf 918828892453707914)) (node (lf 1482905) (lf 139651667968076) (lf 1482905) (lf 1482905)) (node (lf 1826971) (lf 1130511269615927332) (lf 1826971) (lf 1826971)) (node (lf 17249067233) (lf 8560027918612425900046) (lf 17249067233) (lf 17249067233))) (node (node (lf 118209782145171) (lf 1144037461594194016) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 7896125296833490157620) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1044943975603830854) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 7305658333195195957270) (lf 3359035) (lf 3359035))) (node (node (lf 8412526040113556504708) (lf 7896107267041817853976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028745) (lf 1130512367248523272) (lf 7047028745) (lf 7047028745)) (node (lf 7315497005) (lf 675614713043927048) (lf 7315497005) (lf 7315497005)) (node (lf 3309943) (lf 129756331606048) (lf 3309943) (lf 3309943)))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 17181573296) (lf 10134560903)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 138000521674774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 666609712812425228) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691770441736) (lf 954868685058244672) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 1548443) (lf 7896017206044386557996) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 882796796832153638) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 675621310113693716) (lf 3318163) (lf 3318163))) (node (node (lf 10330320810210796666888) (lf 9371648634557661675544) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 565315) (lf 9371900852629469298742) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1062977065811017832) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 1107999867609726998) (lf 3211591) (lf 3211591))) (node (node (lf 7046750217) (lf 9371954879332323426328) (lf 7046750217) (lf 7046750217)) (node (lf 630859) (lf 85221546655756) (lf 630859) (lf 630859)) (node (lf 909419) (lf 891787497707929608) (lf 909419) (lf 909419)) (node (lf 3473791) (lf 7305658340891777351716) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 954870333587488792) (lf 9076689887159191650340) (lf 1138821)) (node (lf 97318390292621) (lf 6715398554930970476572) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 96767426281486) (lf 130306155323533) (lf 130306155323533)) (node (lf 24696946792) (lf 9002758780282980319240) (lf 24696946792) (lf 24696946792))) (node (node (lf 900803497552822404) (lf 16912769148) (lf 1153049061109858372) (lf 900803497552822404)) (node (lf 16443154597) (lf 123157382692916) (lf 16443154597) (lf 16443154597)) (node (lf 9076798001593970114710) (lf 137999849668640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 140749300662284) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371656237060) (lf 1144024269602144328) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 16846028976) (lf 17114603743) (lf 17114603743)) (node (lf 3440925) (lf 1071953478270435348) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873420) (lf 8264916047727113371672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670172896167502018) (lf 9298113886230101524552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 140754334629998) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 1044926379994693664) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 810737553593761820) (lf 882802295128490022) (lf 4630585349)) (node (lf 1433647) (lf 7822284264148849655836) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 85222083526676) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798452) (lf 8781532959386884407304) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5167751181) (lf 1008900885470511148) (lf 1153056757825585222) (lf 5167751181)) (node (lf 16577388711) (lf 138551351017536) (lf 16577388711) (lf 16577388711)) (node (lf 761931) (lf 138005084799008) (lf 761931) (lf 761931)) (node (lf 14093884496544365527102) (lf 738668406630514702) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7822230220957885309074) (lf 1008922877850550356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592303) (lf 9371954891426951331886) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1044942876092203076) (lf 1892581) (lf 1892581)) (node (lf 3440941) (lf 1062931982679539734) (lf 3440941) (lf 3440941))) (node (node (lf 1368227) (lf 7084369463003828371480) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 1130485978969063432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 8559928836122088685576) (lf 16040943819) (lf 16040943819)) (node (lf 3457393) (lf 114362363183136) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221798021) (lf 1144003926019784732) (lf 9076861025044543668262) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 9371900838335818137628) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704818709) (lf 1098963531162615828) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086116386390070) (lf 1153049057083326472) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 122887) (lf 1135006073083625524) (lf 122887) (lf 122887)) (node (lf 499755) (lf 139652204838996) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 138002669273124) (lf 2056395) (lf 2056395)) (node (lf 17249050817) (lf 114361021612046) (lf 17249050817) (lf 17249050817))) (node (node (lf 963870386017198226) (lf 85772107743256) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1441187619047702560) (lf 9298113875234985246772) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852597349) (lf 1071965573368102982) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 1153012774138593302) (lf 3408193) (lf 3408193))) (node (node (lf 30239724199943) (lf 7896125281440327368728) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035271) (lf 1130531058946473992) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 7231799291609604079624) (lf 130307900154029) (lf 130307900154029)) (node (lf 3219847) (lf 17181573152) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 13423108168) (lf 1108015262517346412) (lf 11208351879)) (node (lf 16308953267) (lf 98967723868206) (lf 16308953267) (lf 16308953267)) (node (lf 6376054855) (lf 1130512368188047382) (lf 6376054855) (lf 6376054855)) (node (lf 16577896681) (lf 936831195260567564) (lf 16577896681) (lf 16577896681))) (node (node (lf 1543675923) (lf 963875879145463872) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 7527091331768779194412) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 114360350629926) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 96766955618324) (lf 3482023) (lf 3482023))) (node (node (lf 10268876937) (lf 100065759117336) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 9371846814931498893376) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130537662458789992) (lf 15369543845) (lf 15369543845)) (node (lf 3440973) (lf 1153049058022850582) (lf 3440973) (lf 3440973))) (node (node (lf 162734700527624) (lf 98966515908636) (lf 162734700527624) (lf 162734700527624)) (node (lf 1679437) (lf 96767426265100) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 1071931485487104008) (lf 909359) (lf 909359)) (node (lf 734172511369134104) (lf 1153012775078117412) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 1138823) (lf 1134996726496591896) (lf 1071971071530221604) (lf 1138823)) (node (lf 130304007577765) (lf 7379508363183486566428) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 114359612325902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 891809492369981448) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885804043) (lf 17046683715) (lf 1044949476047650886) (lf 2885804043)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 107762541953056) (lf 6510272585) (lf 6510272585)) (node (lf 14020088513050138345532) (lf 140751448145932) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 117108525670547) (lf 1008918477656555596) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 9371909854331165917228) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348640) (lf 138004548419692) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195173) (lf 9076843000750429503508) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777241) (lf 7822203197156533583896) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 9298113888429124780108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 1107976775717404704) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 900809546141335580) (lf 1071953479478394918) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 9371810766343270563868) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15034097864) (lf 96767426330644) (lf 15034097864) (lf 15034097864)) (node (lf 16443662517) (lf 8560181037701221892104) (lf 16443662517) (lf 16443662517))) (node (node (lf 112711552835723) (lf 864786796906020910) (lf 140753327751276) (lf 112711552835723)) (node (lf 12953510069) (lf 117661166649416) (lf 12953510069) (lf 12953510069)) (node (lf 1827037) (lf 17181138976) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 1044913185855111182) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237015) (lf 1144030862041055299) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 7822284277342989189172) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 1071964473856475204) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 140747554947094) (lf 3457327) (lf 3457327))) (node (node (lf 3557138469) (lf 7379562404179991855128) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 1130493675550572552) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501035) (lf 666607513789169672) (lf 8389501035) (lf 8389501035)) (node (lf 3195253) (lf 1107993268392067104) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4764803079) (lf 13087637548) (lf 140750643134532) (lf 4764803079)) (node (lf 106114751783085) (lf 9372080982320913285148) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 140754333892628) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 9076870015751124008968) (lf 17114783987) (lf 17114783987))) (node (node (lf 95667109314694) (lf 954863187500105782) (lf 95667109314694) (lf 95667109314694)) (node (lf 516139) (lf 138553498501216) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1071946881670430756) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 7305793436785970806798) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 6715317487938654404632) (lf 1253401) (lf 1253401)) (node (lf 17248559295) (lf 9298167918430513791028) (lf 17248559295) (lf 17248559295)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 7305793441184017317910) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 7896161310237346398232) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 1130534357481406472) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 8707538817509052563464) (lf 139104127393965) (lf 139104127393965)) (node (lf 3441021) (lf 1071986461069115424) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13356032135) (lf 13690830915) (lf 140753998577782) (lf 13356032135)) (node (lf 64324987297813) (lf 112161863598126) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667543) (lf 1130533258909286422) (lf 7986667543) (lf 7986667543)) (node (lf 2023657) (lf 96766418747404) (lf 2023657) (lf 2023657))) (node (node (lf 12013723795) (lf 1135012670153392192) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 7527136367765052981292) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 1062940781927301158) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 1071938082556870676) (lf 3408145) (lf 3408145))) (node (node (lf 1269907) (lf 116558433779736) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 9298077853035035983936) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 140754334580840) (lf 7986815079) (lf 7986815079)) (node (lf 3359055) (lf 1153056754604359702) (lf 3359055) (lf 3359055))) (node (node (lf 11611234443) (lf 112160655638556) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 1044920335097200652) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773452463) (lf 7305649318299359805448) (lf 140203773452463) (lf 140203773452463)) (node (lf 13087473688) (lf 1044931881579905060) (lf 13087473688) (lf 13087473688))))) (node (node (node (node (lf 1204363) (lf 1144021517937393688) (lf 8707908128071660404772) (lf 1204363)) (node (lf 103915460010125) (lf 9297969746852769595420) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1062934733740933134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1071953477465128968) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 878300894926897196) (lf 8707908146763358076998) (lf 13624270987)) (node (lf 11437512784544503578646) (lf 123157516910646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510256153) (lf 13959913504) (lf 6510256153) (lf 6510256153)) (node (lf 9445872513900345131228) (lf 1153051256375050252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117108257235077) (lf 1135019269370642508) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 138005085290612) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211559) (lf 1153055654958497812) (lf 3211559) (lf 3211559))) (node (node (lf 4362346521) (lf 7084360455804573614104) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821732469624815622) (lf 9298122900026426048596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 8559919828922833928200) (lf 15638241481) (lf 15638241481)) (node (lf 3539297) (lf 13960085536) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000343173) (lf 954852741669879836) (lf 8707745999584586399782) (lf 10000343173)) (node (lf 105015240155303) (lf 7822338307344378200092) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309199059) (lf 1130512368053829652) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 1153030365385375752) (lf 16443547861) (lf 16443547861))) (node (node (lf 112711552966797) (lf 864790095440904244) (lf 1153055660595642472) (lf 112711552966797)) (node (lf 1581239) (lf 116561923440716) (lf 1581239) (lf 1581239)) (node (lf 1810587) (lf 1130494776941264932) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 140747018076174) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10256777044238889312262) (lf 1144031961552699459) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819292335) (lf 9371810779537410097204) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1130538759554515012) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 936838892513165334) (lf 3424565) (lf 3424565))) (node (node (lf 810742502000967812) (lf 8265006119719660945432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259986953) (lf 138000521560072) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693645) (lf 8559955857719852957704) (lf 7315693645) (lf 7315693645)) (node (lf 3162487) (lf 1062958370958917664) (lf 3162487) (lf 3162487)))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 140750777352262) (lf 2617434119)) (node (lf 12886352046) (lf 105564659515436) (lf 12886352046) (lf 12886352046)) (node (lf 1098999269653364932) (lf 738675561106538518) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 5460875833932270125068) (lf 17114783959) (lf 17114783959))) (node (node (lf 1006739465) (lf 900827140743299136) (lf 1006739465) (lf 1006739465)) (node (lf 94905178124558540946620442) (lf 9371729710346070769708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 140748495478820) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 8707908115977032499214) (lf 3227907) (lf 3227907))) (node (node (lf 1677910025) (lf 7822122132363240767512) (lf 1677910025) (lf 1677910025)) (node (lf 141300197728433) (lf 8265006136212335362102) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443580645) (lf 138004548681836) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 8560181045397803286550) (lf 3260741) (lf 3260741))) (node (node (lf 1035927981061849222) (lf 8265105198911463276568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 1130538755527983112) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930401964) (lf 738665108095631368) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3359103) (lf 140753461166112) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4899151881) (lf 14228676692) (lf 9076689904751377694788) (lf 4899151881)) (node (lf 11363716799950764670996) (lf 138550143057966) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 118211661586583) (lf 1130537656955863062) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105577) (lf 1107962482066194444) (lf 2105577) (lf 2105577))) (node (node (lf 29139004465171) (lf 1144021520621748288) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150015983770) (lf 9298023798844391161900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1130537658029604902) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 792723704303091732) (lf 3277077) (lf 3277077))) (node (node (lf 85835946946058649289785356) (lf 139648178307096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115941660810297348) (lf 9298113881832055013440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663)) (node (lf 3539279) (lf 114360215437344) (lf 3539279) (lf 3539279))) (node (node (lf 8633859947400709554314) (lf 138548935098396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 1071941932861472780) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663150) (lf 9002749773083725561864) (lf 139654017663150) (lf 139654017663150)) (node (lf 819744752580083736) (lf 1107982276363206692) (lf 819744752580083736) (lf 819744752580083736)))))) (node (node (node (node (node (lf 548871) (lf 918823944382414872) (lf 1153029267752779812) (lf 548871)) (node (lf 11068532865973856059404) (lf 7895981168451274506268) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510062301381) (lf 85221680873486) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522370664) (lf 936839991085285384) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 83572078723204) (lf 15033720928) (lf 140751448604740) (lf 83572078723204)) (node (lf 12685058197) (lf 112162266251316) (lf 12685058197) (lf 12685058197)) (node (lf 1108007568553951382) (lf 90170355646496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089211) (lf 792724803277864972) (lf 2089211) (lf 2089211))) (node (node (lf 46732801187861) (lf 963880284506996808) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389140541) (lf 7896125292435443646508) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 108863463579718) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 9002758786880050085908) (lf 3424537) (lf 3424537))) (node (node (lf 846763051944411276) (lf 7527046284777389129752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377215173) (lf 9372081002112122585152) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863)) (node (lf 3342681) (lf 96768163627040) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7158066364012550996100) (lf 878296495806578716) (lf 9076861023945032040484) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 9371765730346996776988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1504262753647902734) (lf 1107970730014720014) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 68727329300533) (lf 936856483759947784) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1946263557) (lf 918841537910636588) (lf 1153051260267364422) (lf 1946263557)) (node (lf 12819292311) (lf 116561118134336) (lf 12819292311) (lf 12819292311)) (node (lf 1549291054145536024) (lf 138004547862560) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2089087) (lf 7305586271203111387150) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283269) (lf 963886881576763476) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091037) (lf 9371864819434403758126) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 891820488761327684) (lf 942181) (lf 942181)) (node (lf 3244331) (lf 891795194289324054) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 8264952076524132401176) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 698139315229851656) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 6051171642093026263048) (lf 16040960235) (lf 16040960235)) (node (lf 3285391) (lf 135251742343200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 1134996726765027356) (lf 9076843010646034153510) (lf 13221601413)) (node (lf 131403519221903) (lf 7896161312436369653788) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 1130533258775068692) (lf 1744981) (lf 1744981)) (node (lf 65428660084791) (lf 8781695088973470040072) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7527046286980775231620) (lf 963877534721294388) (lf 1153056760375722092) (lf 7527046286980775231620)) (node (lf 1581209) (lf 117661971955796) (lf 1581209) (lf 1581209)) (node (lf 1728715) (lf 891802896575283236) (lf 1728715) (lf 1728715)) (node (lf 17249067201) (lf 792724803412082702) (lf 17249067201) (lf 17249067201))) (node (node (lf 118209782145159) (lf 1144052854756982908) (lf 118209782145159) (lf 118209782145159)) (node (lf 1441187619047702560) (lf 9298077846437966217268) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990819) (lf 1130531063107223622) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 8560036930209727168534) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 114359612276744) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 6051207670890045292552) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342711) (lf 130855843250208) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 1062977067220303976) (lf 11208302727)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 882790749182656534) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 6051198665889813790732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 149535728975884) (lf 954868679756505152) (lf 149535728975884) (lf 149535728975884)) (node (lf 2056381) (lf 8264952087519248678956) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 1130511269750145062) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 936831195797438484) (lf 3326211) (lf 3326211))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 9371909859828724056118) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1130533264412213352) (lf 15906676901) (lf 15906676901)) (node (lf 3260743) (lf 140751448227862) (lf 3260743) (lf 3260743))) (node (node (lf 7046733833) (lf 9372080980121890029592) (lf 7046733833) (lf 7046733833)) (node (lf 15772262603) (lf 137998104789004) (lf 15772262603) (lf 15772262603)) (node (lf 909415) (lf 114358336356360) (lf 909415) (lf 909415)) (node (lf 3506559) (lf 936839992964333604) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 963853888912908312) (lf 1153030367264423972) (lf 1204357)) (node (lf 130304007577771) (lf 9297942725255005323292) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 882790748645785614) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 9076545756577952743432) (lf 7986913395) (lf 7986913395))) (node (node (lf 109961364447366) (lf 16912449603) (lf 9076861041537218084932) (lf 109961364447366)) (node (lf 16443154581) (lf 138550545711156) (lf 16443154581) (lf 16443154581)) (node (lf 6510272597) (lf 11812429856) (lf 6510272597) (lf 6510272597)) (node (lf 68727329366109) (lf 936857583540027404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321931657363) (lf 954875276826345539) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 127555161251944) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 140749300727828) (lf 3473693) (lf 3473693))) (node (node (lf 8117414155484147122316) (lf 9297933715856727310360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7822338331541218279556) (lf 9371900862525073948744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 140753864188020) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 1062940778772611104) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 864780749122306076) (lf 114361021808678) (lf 1409392645)) (node (lf 61026049777679) (lf 7896071240443822080028) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734856) (lf 137998641659924) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 9076680864566774104072) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 42334217805837) (lf 1135014320024813612) (lf 140753059315816) (lf 42334217805837)) (node (lf 16577388695) (lf 139650862661696) (lf 16577388695) (lf 16577388695)) (node (lf 761883) (lf 135250333057056) (lf 761883) (lf 761883)) (node (lf 115457101795695841518534718) (lf 747675606019473422) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7822230218758660702340) (lf 1135023665269669972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523358271) (lf 9372080992216517935150) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 1071939182068498454) (lf 3457325) (lf 3457325))) (node (node (lf 1400995) (lf 7379517368183718068248) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 85221278220296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 8707502788712033533960) (lf 15772246187) (lf 15772246187)) (node (lf 3482023) (lf 1044942872669356064) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 1144000075715338268) (lf 1153052357631524902) (lf 1105927)) (node (lf 8781505959783715651726) (lf 8265105201110486532124) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7852433429) (lf 1130537656821645332) (lf 7852433429) (lf 7852433429)) (node (lf 13798732086116386258998) (lf 9003074032256896827400) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 385039) (lf 1135014320561684532) (lf 385039) (lf 385039)) (node (lf 499739) (lf 123159664394326) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 141304224555201) (lf 1044931880103510030) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7896026202252887867526) (lf 6346382606463792283672) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175926223028256) (lf 9371900851529957670964) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258181) (lf 1130534361642156102) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 891809493309505558) (lf 3440961) (lf 3440961))) (node (node (lf 56628540203047) (lf 8265060162915189489688) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 1062934733338279944) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 7305586267904576503816) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375485) (lf 1071984262045827104) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355835527) (lf 13422362691) (lf 140753327489132) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 100067235512366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6376054807) (lf 1044920335768289302) (lf 6376054807) (lf 6376054807)) (node (lf 2023669) (lf 8781325796003048243212) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 963877535526600768) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 7822239236948668891180) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 138002669289510) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 882786895388737556) (lf 3514795) (lf 3514795))) (node (node (lf 84122707067016) (lf 105563317338136) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 7822338327135587500096) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1108013062084804712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457357) (lf 9076861016248450646038) (lf 3457357) (lf 3457357))) (node (node (lf 3154485291) (lf 100066027552796) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 882790748511567884) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735143) (lf 1107960283042938888) (lf 8523735143) (lf 8523735143)) (node (lf 878287699444989976) (lf 882802294994272292) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 1204359) (lf 1135014318682636312) (lf 1098992669294493732) (lf 1204359)) (node (lf 103915728511117) (lf 7527082315773431414812) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 138002669092878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 114361021562888) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 17047249022) (lf 1098992671576195142) (lf 9597722763)) (node (lf 65424633159703) (lf 112162400469046) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272537) (lf 138001863180320) (lf 6510272537) (lf 6510272537)) (node (lf 114852565098911132447113276) (lf 8707908114877520871436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86321931657349) (lf 1008918473160097859) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559213) (lf 9298167914032467279916) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 130853696135278) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260709) (lf 1153049057888632852) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 7895990173451506008088) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 5239505895649074839560) (lf 1908841) (lf 1908841)) (node (lf 3473761) (lf 140748628738080) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 900827138327379996) (lf 1098975077242667046) (lf 4630683653)) (node (lf 97318524510375) (lf 7822320292945868685340) (lf 97318524510375) (lf 97318524510375)) (node (lf 123159329734856) (lf 138000521658388) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549861) (lf 8707754990291166740488) (lf 16980549861) (lf 16980549861))) (node (node (lf 95118293049477) (lf 954870335063883822) (lf 140753461969006) (lf 95118293049477)) (node (lf 12282405017) (lf 123158724870216) (lf 12282405017) (lf 12282405017)) (node (lf 1810643) (lf 17180876832) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106302) (lf 1062927584633028622) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 47832447000599) (lf 1144030866671910996) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575607) (lf 7896071253637961613364) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 1130534361507938372) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 6125057705276382412822) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044026257412) (lf 7527136356769936703512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 747682759421771784) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 792714907404632072) (lf 7315742797) (lf 7315742797)) (node (lf 3277173) (lf 140750642249760) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1543626759) (lf 11678277678) (lf 114362498285638) (lf 1543626759)) (node (lf 105564995961004) (lf 95669054717996) (lf 105564995961004) (lf 105564995961004)) (node (lf 134705007206597) (lf 85222217744406) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 1153052355618258952) (lf 16577880279) (lf 16577880279))) (node (node (lf 11678113930) (lf 954870335600754742) (lf 11678113930) (lf 11678113930)) (node (lf 516123) (lf 139653010145376) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1130534359360454692) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 936856484162600974) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 7084252369413516525592) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197744817) (lf 9372080995515052818484) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 127557308735592) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 9076680872263355498518) (lf 3547567) (lf 3547567))) (node (node (lf 819750800901554310) (lf 8265096191712208519192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595131529) (lf 1098963530357309448) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598604) (lf 8781325793804024987656) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473789) (lf 1108015258624950304) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122313) (lf 13691805772) (lf 936857587298123844) (lf 1122313)) (node (lf 11363464594523139899412) (lf 116559910174766) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426781003847) (lf 1071941933532561430) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985321) (lf 114358604791820) (lf 17248985321) (lf 17248985321))) (node (node (lf 14161436819) (lf 1135014321366990912) (lf 14161436819) (lf 14161436819)) (node (lf 1400987) (lf 7822284272944942678060) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 1130533259983028262) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 1098959680723746836) (lf 3457297) (lf 3457297))) (node (node (lf 1269899) (lf 117657945423896) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 9371864829330008408128) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1071986464089030764) (lf 7047274567) (lf 7047274567)) (node (lf 3408207) (lf 747687700647411744) (lf 3408207) (lf 3408207))) (node (node (lf 15772000427) (lf 116558702215196) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 1130531059214909452) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139654017663206) (lf 936838891573641224) (lf 139654017663206) (lf 139654017663206)) (node (lf 774708756306296856) (lf 1062946280089419812) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 9003056033251550101540) (lf 1335435)) (node (lf 130303739076749) (lf 9371756723147742019612) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1130533258372415502) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 1098975075229401096) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 864785690951942188) (lf 8781695123058330501190) (lf 13624500363)) (node (lf 12282388647) (lf 138550679928886) (lf 12282388647) (lf 12282388647)) (node (lf 6510157849) (lf 16846028832) (lf 6510157849) (lf 6510157849)) (node (lf 9445872513900345131196) (lf 9076870017950147264524) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117110136316053) (lf 1144026463994478659) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058205) (lf 8265006131814288850990) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 135251742646390) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260711) (lf 738672804677025814) (lf 3260711) (lf 3260711))) (node (node (lf 6509830169) (lf 7379508360984463310872) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 9371909876321398472788) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 8707493781512778776584) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162467) (lf 127555160834080) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074084997) (lf 954870333855924252) (lf 8560181054193896308774) (lf 11074084997)) (node (lf 97318524477583) (lf 7896125283639350624284) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 138002669142036) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1044949471886901256) (lf 16443416757) (lf 16443416757))) (node (node (lf 774704907278172292) (lf 878307492533633076) (lf 1153056760107286632) (lf 774704907278172292)) (node (lf 1499289) (lf 117661435084876) (lf 1499289) (lf 1499289)) (node (lf 1827027) (lf 96768030367780) (lf 1827027) (lf 1827027)) (node (lf 17249067261) (lf 6125057700878335901710) (lf 17249067261) (lf 17249067261))) (node (node (lf 118207768879251) (lf 1144031966183538774) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325175) (lf 7822320306140008218676) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891)) (node (lf 3473717) (lf 8560027923010472411158) (lf 3473717) (lf 3473717))) (node (node (lf 1026919682631049378) (lf 9298023787849274884120) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047028805) (lf 882790748243132424) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 8707529810309797806088) (lf 7315693613) (lf 7315693613)) (node (lf 3211639) (lf 1107994367903711264) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 127557308907624) (lf 4764917767)) (node (lf 12886352044) (lf 109962706092076) (lf 12886352044) (lf 12886352044)) (node (lf 990909030104334484) (lf 1130493676490096662) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 5534662810227242549260) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214715405) (lf 918839888039215168) (lf 2214715405) (lf 2214715405)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 140754334023716) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 9076861011850404134926) (lf 3260675) (lf 3260675))) (node (node (lf 2214797333) (lf 7895909108658213191704) (lf 2214797333) (lf 2214797333)) (node (lf 17248559281) (lf 9298023804341949300790) (lf 17248559281) (lf 17248559281)) (node (lf 15638241477) (lf 138004682899566) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 8707754997987748134934) (lf 3293509) (lf 3293509))) (node (node (lf 8486322024707295297670) (lf 9298122867041077215256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 140747891343368) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 747672307484590088) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3383707) (lf 1108019656671526944) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598025) (lf 14362632278) (lf 1153030369411907652) (lf 598025)) (node (lf 12148170917) (lf 139649654702126) (lf 12148170917) (lf 12148170917)) (node (lf 135804653068487) (lf 1107970730551590934) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753999134952) (lf 140746883858444) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 29139004497941) (lf 918844288233209928) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 9371810775139363586092) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 140748629696550) (lf 6510338135) (lf 6510338135)) (node (lf 3326229) (lf 936838892378947604) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 6641602569237720039448) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115943859833552900) (lf 9371900858127027437632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 1108015261108060268) (lf 7986798631) (lf 7986798631)) (node (lf 3178841) (lf 1044925280483049504) (lf 3178841) (lf 3178841))) (node (node (lf 1417261) (lf 139648446742556) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1098963530625744908) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017630382) (lf 9076536749378697986056) (lf 139654017630382) (lf 139654017630382)) (node (lf 864780748853870616) (lf 140749300858916) (lf 864780748853870616) (lf 864780748853870616)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954852741401444376) (lf 936857585150640164) (lf 77978150488493595035746308)) (node (lf 11068532865973856010252) (lf 8264916049926136627228) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306155323589) (lf 738675560569667598) (lf 130306155323589) (lf 130306155323589)) (node (lf 24696963180) (lf 8560036922513145774088) (lf 24696963180) (lf 24696963180))) (node (node (lf 900803497552822404) (lf 15033172035) (lf 8707908145663846449220) (lf 900803497552822404)) (node (lf 16443220149) (lf 116560312827956) (lf 16443220149) (lf 16443220149)) (node (lf 1108003719927611542) (lf 137999715434528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 8707610877302113878028) (lf 2056435) (lf 2056435))) (node (node (lf 83418980732527781374738436) (lf 1135017070347386952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 1040479) (lf 138001998282822) (lf 1040479) (lf 1040479)) (node (lf 3375389) (lf 9076545763175022510100) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 7822194189957278826520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 7822338331533634011208) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 1108016360619688046) (lf 15638257831) (lf 15638257831)) (node (lf 3359067) (lf 882796790993436704) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 783715955829489692) (lf 1153051257985663012) (lf 1089541)) (node (lf 8707709974640019669132) (lf 7379562406379015110684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262754990112782) (lf 140747891392526) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 68727329169461) (lf 8560172030501967134728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3020136461) (lf 954857689941966892) (lf 1153052359779008582) (lf 3020136461)) (node (lf 16577454263) (lf 117660629778496) (lf 16577454263) (lf 16577454263)) (node (lf 1549291054011318296) (lf 130852286480416) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 14093884496544902529118) (lf 8781325797102559870990) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6641530511650192507012) (lf 1008922875703066708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 7896161322331974303790) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1130512371275055172) (lf 942183) (lf 942183)) (node (lf 3326251) (lf 114359275880470) (lf 3326251) (lf 3326251))) (node (node (lf 352291) (lf 9297969744653746339864) (lf 352291) (lf 352291)) (node (lf 963880284776317062) (lf 1130484879457419272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 6124958618387998687240) (lf 15906726091) (lf 15906726091)) (node (lf 3375473) (lf 17181311008) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074183301) (lf 1134992876326379548) (lf 1153049059096592422) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 8265096193911231774748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 1071941933398343700) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 9003056017858387312648) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828892453707908) (lf 1008905283517022260) (lf 1153055660998295662) (lf 918828892453707908)) (node (lf 105565331554456) (lf 123159530176596) (lf 105565331554456) (lf 105565331554456)) (node (lf 2056403) (lf 1130512369127571492) (lf 2056403) (lf 2056403)) (node (lf 141304358772929) (lf 936839991487938574) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 819738705199775878) (lf 1144052852273938499) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 175926223028284) (lf 9371864822732938641460) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 1062958374113345606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 9002758787979561713686) (lf 3350935) (lf 3350935))) (node (node (lf 3691372583) (lf 9371846792941266337816) (lf 3691372583) (lf 3691372583)) (node (lf 128106595147973) (lf 138002669043720) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 6124994647185017716744) (lf 139104127639757) (lf 139104127639757)) (node (lf 3449251) (lf 134154378182688) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 1099005864239333480) (lf 13355786375)) (node (lf 16308936883) (lf 138550008840236) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1130511268676403222) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 7231790286609372577804) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 149535728975880) (lf 954870336271843392) (lf 149535728975880) (lf 149535728975880)) (node (lf 1564851) (lf 9297969755648862617644) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 891803996086911014) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 1153003977911222292) (lf 3350935) (lf 3350935))) (node (node (lf 10268893333) (lf 95667712540696) (lf 10268893333) (lf 10268893333)) (node (lf 614467) (lf 9371954895824997842998) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1071984265065775208) (lf 16443547845) (lf 16443547845)) (node (lf 3375437) (lf 8707908120375079010326) (lf 3375437) (lf 3375437))) (node (node (lf 162730271342600) (lf 94568469331996) (lf 162730271342600) (lf 162730271342600)) (node (lf 13758980235) (lf 738675560435449868) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 1044909887320227848) (lf 1040495) (lf 1040495)) (node (lf 3539327) (lf 8707610890496253411364) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 1008895936929988632) (lf 1044949473765949476) (lf 1335429)) (node (lf 103915728511141) (lf 9371729701549977747484) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 891797947900542990) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 1153012773199069192) (lf 7852679219) (lf 7852679219))) (node (node (lf 109961364447364) (lf 16913031292) (lf 1153052359644790852) (lf 109961364447364)) (node (lf 134702322458773) (lf 139650057355316) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167561) (lf 16845766688) (lf 5839167561) (lf 5839167561)) (node (lf 14020088513050675347516) (lf 9076689873965052117004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117108257235091) (lf 954875284275494988) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107757) (lf 9371900847131911159852) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 138004279984232) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 8707908119275567382548) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 9371720692151699734552) (lf 2214830105) (lf 2214830105)) (node (lf 8412634141899923931268) (lf 9371909869724328706120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 140754334679156) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 1071947978161569824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 864776894858919964) (lf 1044931881714122790) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 8265006121918684200988) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027423944) (lf 738675560972320788) (lf 14027423944) (lf 14027423944)) (node (lf 16980549875) (lf 1153029265873731592) (lf 16980549875) (lf 16980549875))) (node (node (lf 95118293049483) (lf 1144008874291871788) (lf 1071986467645800556) (lf 95118293049483)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 138005219033120) (lf 778315) (lf 778315)) (node (lf 141304358953199) (lf 96766552965134) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7822230220957683957892) (lf 1135023667417153620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309039) (lf 7379562419573154644020) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1062957274601717828) (lf 1990885) (lf 1990885)) (node (lf 3522861) (lf 1098960780235374614) (lf 3522861) (lf 3522861))) (node (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 137997836353544) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 8781289765007005958152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506545) (lf 1062957271447273504) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1543577607) (lf 1144021518205829148) (lf 891820490170613828) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 9371909845535072895004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 1107970730417373204) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 9076861008551869251592) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 95667109314694) (lf 1144013272338382900) (lf 95667109314694) (lf 95667109314694)) (node (lf 1007677) (lf 138552827412566) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1130531060825522212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248821441) (lf 1071953477867782158) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870386017198214) (lf 6420169582758764707864) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 175926223011872) (lf 8265105214304626065460) (lf 175926223011872) (lf 175926223011872)) (node (lf 7047258149) (lf 1107994370387132486) (lf 7047258149) (lf 7047258149)) (node (lf 3473729) (lf 1107982275423682582) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120685952352403462) (lf 9298077831044803428376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 1130533257969762312) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 936831194992132104) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391869) (lf 1108013059601661984) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208417415) (lf 13423370312) (lf 140753461706862) (lf 11208417415)) (node (lf 1482805) (lf 105564793733166) (lf 1482805) (lf 1482805)) (node (lf 7986667591) (lf 1130531059885998102) (lf 7986667591) (lf 7986667591)) (node (lf 17249001705) (lf 1153003977374351372) (lf 17249001705) (lf 17249001705))) (node (node (lf 12013707411) (lf 1008911880586788928) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 1044926383417786406) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 114359141662740) (lf 3547567) (lf 3547567))) (node (node (lf 237595) (lf 109961363914776) (lf 237595) (lf 237595)) (node (lf 1663171) (lf 7896125303430559924288) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1130538761970434152) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 9076897045045469675542) (lf 3490125) (lf 3490125))) (node (node (lf 90068884478223274941366282) (lf 105563585773596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601153092) (lf 114359612309516) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735087) (lf 140746615422984) (lf 8523735087) (lf 8523735087)) (node (lf 10939990040) (lf 891809494249029668) (lf 10939990040) (lf 10939990040))))) (node (node (node (node (lf 1335431) (lf 1144003925751349272) (lf 1107999868549251108) (lf 1335431)) (node (lf 130304812916909) (lf 7896017197248293535772) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 1044920335231418382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 1044931879700856840) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 783720904101576748) (lf 1107999870830952518) (lf 13624254603)) (node (lf 11437260579116744491030) (lf 116560447045686) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839069209) (lf 108862053597216) (lf 5839069209) (lf 5839069209)) (node (lf 141304224719085) (lf 1153049057351761932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339658901) (lf 1008918479804039244) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953559197) (lf 9372080991117006307372) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 138004682637422) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326245) (lf 9076861015148939018260) (lf 3326245) (lf 3326245))) (node (node (lf 6509830173) (lf 8264925054926368129048) (lf 6509830173) (lf 6509830173)) (node (lf 5839069255) (lf 9298167931624653324364) (lf 5839069255) (lf 5839069255)) (node (lf 860233) (lf 630578716770140168) (lf 860233) (lf 860233)) (node (lf 3490145) (lf 107763951239200) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 918820090991370268) (lf 140749300875302) (lf 4630814725)) (node (lf 97318524510351) (lf 8265042150715703230492) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 882790749048438804) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 8781541966586139164680) (lf 16980549845) (lf 16980549845))) (node (node (lf 112710479093893) (lf 1135014320159031342) (lf 8781713156148537688168) (lf 112710479093893)) (node (lf 1499317) (lf 138551887888456) (lf 1499317) (lf 1499317)) (node (lf 1810635) (lf 17181925408) (lf 1810635) (lf 1810635)) (node (lf 9445881521099733975230) (lf 1071934784021987342) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777027746147745798) (lf 1008923977362178134) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1130537660042870852) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 792723704437309462) (lf 3375413) (lf 3375413))) (node (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028807) (lf 1130494775062216712) (lf 7047028807) (lf 7047028807)) (node (lf 68726792478797) (lf 7305577260705321746440) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309941) (lf 114362497417248) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617368583) (lf 11677491246) (lf 1044943977013116998) (lf 2617368583)) (node (lf 11879694508) (lf 98967589650476) (lf 11879694508) (lf 11879694508)) (node (lf 121510330671253) (lf 82471626735638) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1153055654153191432) (lf 16577880247) (lf 16577880247))) (node (node (lf 11678113926) (lf 1144014371850010678) (lf 11678113926) (lf 11678113926)) (node (lf 1007679) (lf 139654889193596) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 1130537657895387172) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 9076689875064563744782) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 7379400274593406222360) (lf 1677910037) (lf 1677910037)) (node (lf 12953559217) (lf 7527136373262611120182) (lf 12953559217) (lf 12953559217)) (node (lf 6778560549) (lf 138004280246376) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 1153029266813255702) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981531652258) (lf 9298113859841822457880) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035209) (lf 1130537656016338952) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 9076473698983914684424) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506557) (lf 140753326932000) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4899020805) (lf 14228414548) (lf 8560181070686570725444) (lf 4899020805)) (node (lf 11363716799950764785700) (lf 117659421818926) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426780905495) (lf 1130534358420930582) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 1062926485121400844) (lf 2105589) (lf 2105589))) (node (node (lf 7748434236364146507923) (lf 1144019869408149568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 7896071249239915102252) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1071947981182058534) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 1107966880112705556) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 97926681115943860034904130) (lf 7896161332227578953792) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 1130534364192292972) (lf 7047274535) (lf 7047274535)) (node (lf 3457359) (lf 96768029392928) (lf 3457359) (lf 3457359))) (node (node (lf 11745452171) (lf 117658213859356) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1062934733606715404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144045712696983726) (lf 8560027915313891016712) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 878296495538143256) (lf 1071953479344177188) (lf 878296495538143256) (lf 878296495538143256))))) (node (node (node (node (lf 1597579) (lf 10469531676) (lf 9076843009546522525732) (lf 1597579)) (node (lf 6936768500368374268044) (lf 7084369465202851627036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5033746447) (lf 1071941932995690510) (lf 5033746447) (lf 5033746447)) (node (lf 9224480056519836713138) (lf 1107982274484158472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 900814494413422636) (lf 9076843028238220197958) (lf 7453250302387237781643)) (node (lf 12282388631) (lf 139650191573046) (lf 12282388631) (lf 12282388631)) (node (lf 1549291054145634376) (lf 127553751547936) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9445872513900345000124) (lf 1153052355886694412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99516339626117) (lf 1144026468625399884) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091061) (lf 7822320302841473335342) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 138005219508342) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 747680004065984534) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293657) (lf 7527082313574408159256) (lf 53330676293657) (lf 53330676293657)) (node (lf 118210990497927) (lf 9371954913417183887446) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 8781280757807751200776) (lf 1925227) (lf 1925227)) (node (lf 3195235) (lf 129754184122400) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221568645) (lf 963877533110681628) (lf 1044949473900167206) (lf 13221568645)) (node (lf 131403519221927) (lf 8265060165114212745244) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 1044920335634071572) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 1062963870396416008) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 918820095354028164) (lf 900827139937992756) (lf 9076870070726705397868) (lf 918820095354028164)) (node (lf 12953493657) (lf 123158993305676) (lf 12953493657) (lf 12953493657)) (node (lf 1827019) (lf 138000521789476) (lf 1827019) (lf 1827019)) (node (lf 141304359002337) (lf 792723703900438542) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 118207768879239) (lf 1135030262339436640) (lf 118207768879239) (lf 118207768879239)) (node (lf 17114325167) (lf 9371846808334429126708) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 140754334285892) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 9076536757075279380502) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 9371810764144247308312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899512329) (lf 1130511267736879112) (lf 4899512329) (lf 4899512329)) (node (lf 8389501005) (lf 9002677715489687502856) (lf 8389501005) (lf 8389501005)) (node (lf 3252619) (lf 140750776483872) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 129756332163180) (lf 4765048839)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 747682760361295894) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 8707502790911056789516) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214715401) (lf 918839882200670272) (lf 2214715401) (lf 2214715401)) (node (lf 1548467) (lf 7379508371979579588652) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 96768164585510) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 1153051256509267982) (lf 3285391) (lf 3285391))) (node (node (lf 1677893641) (lf 8264843990133075312664) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231151792) (lf 8265060179407863906358) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241445) (lf 138005085552756) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 9002902903167637831702) (lf 3342661) (lf 3342661))) (node (node (lf 2617548809) (lf 9371909843336049639448) (lf 2617548809) (lf 2617548809)) (node (lf 1044949476249747592) (lf 140754333794312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413527748780) (lf 96766150311944) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3408255) (lf 140753998102560) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4899151881) (lf 14362001475) (lf 1044949475913433156) (lf 4899151881)) (node (lf 12148170901) (lf 100067638165556) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 1130538756467507222) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 792723703766220812) (lf 1024123) (lf 1024123))) (node (node (lf 46731190542357) (lf 954873077803057187) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575925) (lf 7822320301741961707564) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 140754334040102) (lf 794719) (lf 794719)) (node (lf 3162391) (lf 9002749779680795328532) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736280084) (lf 6715389545532692463640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 8265105220901695832128) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 1130538762238869612) (lf 6912794663) (lf 6912794663)) (node (lf 3211609) (lf 1071946878649925664) (lf 3211609) (lf 3211609))) (node (node (lf 59926403964965) (lf 7379472334386467536924) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 1107970729880502284) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976937) (lf 1153011673687425032) (lf 7449976937) (lf 7449976937)) (node (lf 864774695835664408) (lf 936856485638996004) (lf 864774695835664408) (lf 864774695835664408)))))))
set_option maxRecDepth 524288 in
private def p33460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56c23889c2a42b163c03383aaa42700340048146a42300240a443a586da0e92907c7a50e01483603683a8a417139c904c5090a3545060399140a40f0464279845ea40310ac900414f860a0bfc1808ae68297053c00a814a88ab197422a52058352010c0dd520381da049a900c4e70a35177e00d80b121f1176e2ef852d0bb547fe33f84e1015646cc2e2820523fb1f54396c7ad0e5947ee0c380ed21f11cbe3aa872ea3f315ac0e151f788a6133a153c5e70dd10a8615382a105f547d63f7819b10c943ae34085e721d547ce0768148a3e31da43e887748e6708c43408732947f02ac51f51ef81da04b28edd1db1d9547b604a80c0a0c3443c17d861b04d9417e82f90610bfe41728f5c11323c547a6367852087f30cdc1fc51e586d6139c27483928a47468c8f245218a4612cc290474585b61d543a247e185361d063f087c70e81479e1b58567072613cc22c834ea3cb25dc0c789f8a3c713cc1a751e1a3c2478c0d0896ca3c725dc8f0c19d03362aa20c5c1710315477e19b85f6a3bb47740cd8195129547764b6818f13dd476e06e8e88a343468c8d051d982ea05c405f443b8876187a3d9c7cb0f65475e04a80d0a3ab09fc09351d38d5e17d28e8c1ad03e600928e7c0170a8d47361b2805f07351c5638a87b58f4a1ed28e5c1ab0b1a151a8e4c1f1048d471e33f90eaa38b00fc1c846198a8e1a1c30c84cea3870cac1a3437986c60de28e0c7c90ec146fe7bb8f9d03c23e12347c67f0d1d46f60708e888c2b1a1c30a51bb82ba112c4ea51b9841a0bea30ac615099d46de31f869e818f0f8c26a83f08187030c00580c6a36b13bc1bf84148f030cac3c051b3861e171434951b18a2646be1a591ad8f2e1e643a851a78a16469a1fcc1f104a609321f9c3f309560fe28d5c68309e218dc35151a989c216fc87551a78d0a1b1c8d2c3390d71468e0ce8197129546868d0895f032a26ea8d0c18f033628ba350c4f50d41184e341869f0d42184c098c5610a8d04ae095800d0261023e0d4803d0ad20a2c0e0408d811e0024046519f80c602328cec04907191b6600d801501a11b5e00386d90dad466e2d583e887fb025c1fe80c088ff01c423f51998d0a194c35b84bd0c3d465e28986ab22d3438c3c847058f8e1c12002c005000245a223fc36d08fe163c1d65195867e1aea8c9c55d071546462af859ca31b06ac8c6518f847a06ac2c981d8a31b0aa40ed4455867a1ad2228c45108aa133a8c5c1ab0b0e07628c4c26b05f5461e2778418a30b01240964781860a0d2a36fc6df0f02128a8c1c0ed0299460618090dc8d771a1435d41d5835607528bfc3c522c545f6252917b8a1e10c28bcc36b0352012c01251778872133a610c3c722d51b8e37187b6983f308460f84cea2eb15ac025838ea2e71e3c3ae51718efe1c4e3e58712a2df119c251516d879645ae2c291628e2f112c4e046fd81de0bea373c6e70e2d08ee37386fc813f05d404f4235847608d417d5169894644d41bd51678f4a1e0204dc09b01a10e9e1b683a6a2c70db41d450f386da458a3bbd0f30eed45962d285f4a2c7164c1d451618b22076a8afc0ed028d4576215851aa1af13b486b515b864206228acc12102260092087c10f023600920c4c4f30311455e277845ca2ab163c8a9c36d0759454689e8512a29f0db42c983aca27705c489d41dd8356164c0ee514d89d210ac20a514b8d861b1435e8b82a27305c489c47738fba1dca8a4c75b0df71e9437d514789d210528a2c6830d41450e3e58758a283164c0ed513f8e121e4a375c6eb0eed1ca63e88728a27b439c3c9512f82e244ba89dc4f722730c5c0c55137862a443289ac7590f961dfa86cc4f721b144ce39d87c70e15437e29490df0ead44be27c912e8d6b1a1435a513182ea0342897c3250315447688e8606a25b1cec3e387d28fb716242fa47378fb61f7439b512b83e20922894c5370a7a17d2893c52b0a5a17d2892c70f0fad448e05085b1221944862f39113223f182488ec7db0fba1e9a88dc0791bbd446687f85c10faa445e30387ab8dd61eaa87fc30d21fd445687187cca2271a0428385e70d4d44461778250a21f06b40d782faa21b07c411250dd8d02179c86e510b8d060c8c2e986a2a1ef19fc87b510980c2022400580d0a20f1bc41a447238e961c263e887088def1bc41a346ed8dda1bda36ac6d50e4607ba39cc7d10e7144161b78371099d43a6874860aa20703e4310845ea203170410250ff89ca1704349426384c643860f8831b05f51f3e0b784e502fd1bc6873874a8dd319fc18785c10c0e1e9c3d486f10dd21dcc3e786930952438287ec9f112de2a0c87dc31d022e0d3a87cc18b030e0c7409650f789ca1a4238cc567072117f63e487188bf717ec29a85fc81ab035400980d6a1eb1f9c3a9c3470ddf1bbc3a947358dde1cd23cec6d50f3a14a2399c7330d5543ce3d687e28e671f8c3d68732a1e308c43d387318fba1cc2877c0ed004943b621c845ea1d7181c34990e98f52439e3e887cea1cb018406850e38fba1f6a870c4ab084d437e3e4879ca1bb0cb428386ab21b70d2c3ed87dd0e9143660b880bb21af0c840c5470f8dda1c3a86ac16f014e060407290d38e121f4437950d189fe144a0c4c171023206221a7c17103110d361a782c90699433e0b784d9060606640bf50cd87ca104a865c3290699) (ReplayFast.packedGroup 6 0x1a369c6d3000d1b8637080068dcb1b940034fe582e2491a7bdc58b07493cee1dc900e9dfb0db49064ec1835247e221dc68708753a061b7919a8d431a0c3504df586d64672665c685234933261b591928f9701bc8c647c58b0e46423b0c17121ad03de0b980f68c3f1a1c30f41fb835a07ea359c6850d651ade34286b68d731a1435c41d9835607620ebc1ab03ad0fa61b783e8830b05c40c2418782e2061a0c6c1710319070e0d481c2838306a40e041bd835206f20dfc1a9037d0e361b5838c87270dac1c945af8d1216ba34fc6830d3d1a76341869c8d371a0c34d43ab86da0eaa136c1af04d9110e1b88442837706a40dd46a38d061a8a3aec31121ed0e3e1b5838e87170dac1c5475980de458238fc06f24511c76035918a83bb01cc0ee470386d645d2380c4f522151946204838e8277009429c81d881af10e424040998132401c3b0805f1fca04ec6fa80591d82018c38080d6813302640a98df50276018c9268084813302646fa813b02d2018c664865101161d0c01f80391dfa3ffc740844b1ef60ef40bc89c1248e255a322c6370da10eb60b4919e813337d41d680988a4f018c01d852582ca021204ccdf501323f942c9865107923ffc1d7836d0276018c77e844b242e1d643e5877f2371026604c8df5075b00ec09d852706b7018c0424099827611fc80b86510aee06943228df507923ffc1b183af06da018c6648ccb1dfa485c292875d08ce1e3c7f883ad0e3e14ec2c590130bfe404438e81cf00ae3b043818099054a0a7c1ad82fa8e3b08ac1d78df507923ffc77e8ff10e060aec12d46458526191492a8fe48c8b149c3228efd052637d409d806322bd191609d847f202e0ebc6fa83c91ffe19442a6836306da018c22592170eba1d643c787cb0f461dfc25184670c8a0eb490d858b0bc6404a381c5270ca237d409d80630896485c3ac87cb0efe0214251800d2501149e09d81691be908a603281ab047a0762111c22305c208a209dcf3b0a4e0154760813b1bea06ac032805d200e164c38081d88a4f3cec9248f3b1bea04ec911901708e606ac3b09141052601942939019075e0f247ff878524a51c0611e8ff08a4f04ec6fa81ab0ec2450414980650b26488c80b8f3b08e619440b58efd242a3ffc1e4916282773cec924921d1e763f9402d86510aee069493d901708e604ec38087030f4a1d1c38e87c5039e4054293521d9e7648747f25291a38a44d4253528f8b1e458a80cc761203237d403386510e86022c77e803f1ffe48561b1854d077a490a80cc36d1bea119c2399215202d0d6e32885ff2022406410b835b04b946e68dc84a2a42f00d490b528d824e006c05e528b80ce4a1e2c59162a49716942ea47618ec2492c9438f3b1bea00ec03187612513054c0425287a4921d8291cc563247149fe12d90e104b9098e19d8262a4470194917501584561a942f785fb20251d8680a8df502d649fc3289007076e15d41b287611e7611c41cd87650f4a1c0409d921da44640623b0c651200e0edc6fa9015007615d41b2806301da48741cd87610f921df42518445025a4a1615b915ea50712d4240528188ce053293fcfe51bea01949289014a4fb0a7417d5015a00e3bf480a901724f719c480c50158ca20edc23792270ec21f243be84a3089a405293cc50d232949de0328084a32f14048cb5275810a002c069516183560abc8b0523b8dae1d8a6facdf50ca2078c7f28ff1247608f406a527383560aac2c881d683b706ac0ed81d9053a08d22efc4f70bbd48be0d5922ea42f0d8c2a69216a4e31c8c1a2526d86ca49b2937c073229d47de07884ce88af115c8fb437b86c60dea04cc5a9013149a60d59268a02b405433b9018a4db11c41cd526b83560aac8a0526985524502917c591245d474e2d291d2a4cf169c267526581d6055c09c474382d61d0a23cc47d08f116de2db8628a4c713bc22f43a986da019c1d452618b02167292fc03f011149762a9844f0c591d0e01d808a85b71f743a182daa4b703ac0ab844b006a042292cc53d0bf1495e1b68585079e0ea292ac1ab228111960b2808a88c3118425a8464a4a73bf4928c03b01091496225803509461dfc3c187cb0f1e1d643e1837b0a4a193a3c2c0eb089604e425187030e8e1e12927c663090d493601d924b9dfa05747bd524982b23dea90ec46708de48740a64107806203ac2258179020d0e461b58390a48f13cc0c352458a5a17e2921c035089603ac1bd81390eae1bfe3e486fea4730dac0229238a4830a1413f82faa1bf1d6422587cb0efe129a2d0c5a121bd48fe0758138a31708f48c5523d8a7214ec012523b9d82037c7bd523988220e3a207c40f0802133a23cc479099d026611b820d013207ea91bc6530a8d403e02992268ca319448075235878e16728dcc46707591e7e3e5879f0a511a662ea85d90d3246e2919c1ab03b51b8e371875c8f771f243dd52318b4a1762917c2ab03b548b62d285f8a307059c8c146518cf64062326c1f905f5149e32885270c9948ae01591c4a453161c8c6522786ca15ec237839aa44b091406a5223852a19c480b5221842a082c17d521f897e104a90ec2ad202d486e0d285770a5147161b1855308920dea244c36d07924712243c487097a1222879c07321e5486621c8484a42f112c1bd471986d61c6209bc365073604dc90787649387)) (q (ReplayFast.packedGroup 6 0xe42959c3c50ca14ac62ae83d10ca1446602491188ca3011432852af87ea1db43c352a78aba4a9a955c55f231f0a240e04c2180e6308285fc07122d5428e2ab83789fab0f442ce4edd87ca16ba74cc07303b504e685f80031c9e35fc6be813900123b7485c8fd51d32010c81281df209641ac2c381db06ae085412e4fd58006393c0708fd49dbb002400580031c9e078c0f2904b20d640940218e99231e428c2108edd253f08f4069518f8006393c8c792aa827342fc09c929f1d314ab62c2859ca5434aa40ed852b038206fc13e8209046a0bec15181d4a53f000c72792a121464a7c955c0db1db94aa6107828303754a9e1e3838ea53f000c727918f253e42e2862c67b2189463e03680031c9e078c825918f20d54a860018e4f1afe35f42108edd254242e40f181e5209641ac812806b047a07540ec829d054614ac952c1c1037e0a0c951c20905f54a860018e4f253f35fc6be906b0e3a412c0ef90250abe07040df820f041209f417d824184820d4412d41398006393c09c902503be412c83581e521721c7476e80df1fa94a761d7859c8273000c72781392096078c83590b90422423209ccd7f1afa41ac09c8211037e4814295852d04fa076c11a801303ae07ec15182fa82730a0c09c52958ad2070292fc4b30909430e2959162a1630c6c886508d8abe06fa7b6c4bd0a353c5e225837a8a4b18f4230421b807a494a09cc21b0375041e91981d90382098c0df40578ad60702001d06b00ae412c8b090bf020e3b740018524805b00fc1e98088800f15ac0df400380ae412c03280031d3200e492f400380ae412c92a829300ca000c78b81071dba024401690b1079a3ffc044808d08ce00fc01e8153028242348128f6d06c6068c02a80eb000e04e202bd0c321724a5402b5293842206fa02bc3ad218642e47b6929300063c5c0ab80eb00ae15fc93dc471026d430e02b80031e2e15dc0f09025011e00f4861844d24f6428c9298f6d2537055c94cd24d08e21b7e36f8764a47703ac048802d2475494e0319252a4f7019c92fc089079a42c291dc36524764932803c03d0375015e1d7805721720edc1de90a3211a156e033925e80af0ebc0838edd00ae06940018f1724f642341d890a300ce1614044859d007a00e42ad90251d32430c1398091200e0eb47b65007806a0d8c075900724b549ee1d781071dba1574940926100ce42fc292c4212145000e01d80031eda018c29240039faa42c400190b907ae45f60b5808c800749ec85184710266121c8588159076e15d492681370ec61d94001914322ce2acc1e9908d0a9a0de41f5917ca4f742c401d806724f54a5e03383cf01114a4e851925780ce495a083c061020e423401f808907a642c2929c1690109041e0309293010a05ac0b48fd51e2e3db494b875b0df6041c9298e98a52f0184949808502d63c5c3aa929721714a4e94c904b252600f481281e1252a42e294cd293075e018438e8229047a42e42c981d50a9a428c14982a91eda49d402e836302d63c5c23889c2a52f4a4c94ac3d721614a4e0308089004e00f401d8039204a3c5c74c855725260eb47b68fd50896041c8a4837aa52701841de90b9076242c48b690a2a50300fc1ea8088a4f70f34044526d822e0c7427b834ea4a701848eb441d82d6021220bc417096e107279fc4711e7d493602e926ca49318bc2a352478c1a4714327878b0eb5490e3928792a45307e42a3521d88e6193a22cc4590725450629a85d49e73450479c521b8c7a116a90bc67b0a4148562258157094548361ae825c9ef3489c2378f78a3ff44a433351fb89d61a6a8fcc28d08b5437e86f8754a3ab162c8a951b981de0ac28dbc4e708b946ce2a9837aa3532acc09a8a92a34b11cc7fd519f807e46762ae838ea3370c5c1a74f3f88de3cfa7bcc76522ce129278ecf1d1ef1464e33c845ea31b13dc0c3518b88ba131420a5175897e146a8b0c065201d4506238847320153c762388f1ca233116438c510b80ce0e9a880c0671fe143fe1f3809ea1f3331466384ce800f483c00350f78ab21672740c0630291100604b84011d01435e2b1838ea1ab16042ce86c3224d40660318088a02f449c93050158d861482809c4ed030d404625e845ea01f08fc2c681d8a00f1bec0034fff8b260eaa7f8c58507551a662b086989387055c921478582ae1e1209bc05d026d1f760b891fa8fa319fc8d447c982e243e23e3c67f22311f0618690d4820f057408347bf8772270a3d6c30f23fd1e9618791008ca30dac32847a3807202123d0c06101091e6607791d48f2f19fc8d9478f8d0646da0bfc16f02fd1a5633f8694836b068c0da418182de06020c1c16f030505ee0b7817a82fb05bc0be437786c60dda1bec36306f9073e0d281ce87370d941cd46ad8d021ab2354c6810d511a9e34086a68f1b19fc87f46918cfe1a42349c67f0d251aae34086aa8eab0ef490b47118eaa1c423bcc7990f2d1dbe3cc87788e8f1e643b746dd8e8e1b72372c7470dc91b863c786e08f071e3c3c1476d8f5a1db2390c7ad0e411bd63d686f48e771f1c39d47258fa21c923b4c7d10ed11c9e3ee87268e7f1f7439f478b8f4a1f020f7c7bf03dd1b4e3e486d28a531e8c29447898f4214a2258c78d09611e1e3c584b08e4f1e1c25847258f1212c20f7c72503dd1b7639381ee800f1b7400346db8db6) (ReplayFast.packedGroup 6 0x4efc1008cbd008e30cc22e844b014e28ea9dfc4bb099a0dcc20d8beb1a220b8c17a8225277d4f1e39e8ca2a78b05e464f53c3a786012c01f8bb0a7872ef401e8cc0a47f0aa49094155809e055491f53bf87da297a9ddc0d91815228e17182f5044a13340b984bb02ea34445f593bf197a080445193bb0835228e65e820102e605d445183ed1a1234041b58025035614cc66f838f07a64f060ef8bb8a77f0b8c17a8225277b05cc0ba81bf035214c401248a382e605d445188a500494eee1b5885100494ee633a86b68f1f13c418f878e8dbf11bc36f9226820f164c0398106a71b06849c653b7851606f29dac0ad03014ece1b8836d09054ec62b1856108b54ebe34485ab099d4eb626c92ea8a4b049429253aba25e010480d53a98a021a040b784d90e494e9e0fb824ca74b0dac1b78412a74713549a353a180f203a2399c1ed019a1cca9cfc4fd0a022e029cec4d9032e4e42399c3330bde1cca9cdc4ff273313640cb9397a7224e5689f8512a727159c88c8391016e0632103c4c5097e1212101c2070596080a9c8c30d014e06029c7c50115594e360cb89eea717065c416538989e61b2431b936f864a1a7a9a8c4f926a1406e27c936e9fcf0c049aa4df99bf2406c0f18fe6a6ef13e49bb5387867e093e32d850d0d6d092e12782e904954e1608c8fe4a70710dc3935381823211729bfc5c321f94df628586c326f70cfc35c537989da43ea9bbc11726dd4dd63649144a6e71b24290537189d6142c35f851ea6df0c941a7536d864a44bc20586a0a6d702841fa535389d64d4a9b4c59103ad4d9e0f687aca6cb110407b5363a69a1484274842ea60f1b1c18c84eb260e1a7a9b0c31922894d7e367851c8e6b15940df423184621cd421353538d9a451299ec4e10d25186e30d92348e570c1c13081b304ea1cac103506d9ffa41b48f1c56503791f4e32e86b68ea7139c969473d8ea6297499e8ab726a62a849b085c1061e0aec1628a9312de09840d991e304ea1cf439d872d0fa64d7c10351e381f203f408089f115620c5c8f1536185822a0a9afc6930f1a028426b89f125862ad29aec33126194d6e3988230a67b4d4c55086cb26794d5e2b485650d454cf69ad8ab526ae4d4c550831909ea1a7c31b933d15614d6e9ab935315420c6435084f50b9a1d4c55083190d3e4b4c52e82bb0c720b1454181bd12de052c04681b323524d6603c8dc4a6af4d4c5509357156a1b3497c427b840e1cac13d5357a6ae2ac49a98aa1267b126c99e5357a6a62a8418c819713e206240ce896ea6ab07b410253538ea629740ca81a113e22ad4276934d157243f427685b10b822adc3649351864a45129a7c5c121f94d3628586c30a391e5e2708796a6970c940c442d986020b643a5834705a60b4410282790e571cec39542d98e521ce416c53498ce2121a9a3c3e307e94d16285851c85b3081416c8278a6731b2497052f18ac248c287ec32d10d7179c283911c8ea74ce4978933902a606540d089f1156a0c8486c915b09da2abc558834f21fa136c07c886b156e189c17f933b225a1f64168875290d70bfc43593190dc22ae29a1c50b0d751b861a3874921c64c32294c6e10a5121ae437886b065a0ca455c931115254d0619686a8a61b141c986533f819a3b8299cd33913e22a840c7933d858a25ba99cd33915414cee18586270d214ce6162896f033a2ad436790d925f14bce88e8607095e4bcc3d45337862a1b2c982531189d60c8c28586bf067a451435b86b90b924c4299ac39509014cce31b9322a663158c1c8532f8dee1a42996c26126394cae1a393298de21a4a993c5e722394c962628418a6470c8c36484eb0d3d4c86349931f8e8e0fba98ec62722594c6e08e845ea62f13b498b53198a161afc28e53178ec20d3c02080af021a0092896c30b225a1a4298ac58d03ad4c4e276834ea6231624309530f8a16146a817c1df205d4c362f386aaa617087c984c56503814c1e19c850b0cda1ada982d12f09f208648a252dd862a094c96e53038872120a14cc1c705314c0627592d2a5ff0f8c21352fda2ea106297dc5e922394be62178520a5ef0ce4362835ea5eb01c48af511da23a1aaa979c76907e947fe2c491fea5e3066c4b752ef8b1e0e92976c5ef0d554bae07e817ea25b44b413c52e98d561ddc21352e78872116a972c3390d8e0d7a971c123069d4b8631c869ea5bf18dc34f52dd866e0d7a96dc4ed23354b6632386a8a5af1b3c96752d58e7609e2969c5090a394b2e96583f0a5a304140c152cf89ce1472966c58703ad1cd639a877aa5971db438647478e8e1f5a964c7d50eda0fd2963c45b21af012486b52c5808e06ea961c4ed22714b06276818aa57f01c41d352bd867649f412852bb8896129c8b380350eb63c5a95ac16523e549662af803d037d44061e79100a1df01a487740f181e2009291ac0ef04d946ce02080c0a323142c35b50c58b02464285cc44f2365412e29b9258805300a41df8f169c9f15a40de41398aba48d2001c0031c9e04e482590c503c642e2835c56b256904e609c906aa557011c95552a58c2e09b2083c56b0096041a147c0470ad20a3c0e05025808a0e326bfc56b00960e4a09cc139047e16349228139047e16340ec800903ae000c7278d7f1afa431485c81e5204a0a8c14e92a4a57303b4144812ca56f0a2c0e052b58096))) (q (q (ReplayFast.packedGroup 6 0x2f340298d791886057c44b8d2f089619ac36f80029af3356441388a31ac60f5c5e683cb1a8e225c69783af1af248ac3ab91c11e7635f2451c1a9112e34bc4138d5902e6130c25d84c902ea4adc5e683cd1a8e4f1c6bc845b08924fe4451808102ca009463893b327c54fe66ac8827256e2f3444b8d2f079a351c2ba854d03520ebc0b98175188600d478b8757238249346388063004a14c40e08169056e051a9e3d2b7011e2f3295bc595256e351c1b693ff27f14ade44b80750b2a209c1ca83dc9aeb15a495b48979ab235d46ac8827078a351c1e98bcd00a60f446b18575075e05cc26184bb099205d444b8cd122f2012c2b593c718864fe4035806f183631c424192b708e248ec6bc845f089a24829e3c89719a2227e2b5804b231d225e6ac882707a62f341e893fa904f209c9e38897183601b4030889e912f225c6978d5928162fdc06e8ca29aeb502c5fb489f9a8e0ee45e64897a78e225c1df8bcc912f209c03383b11a8d209ea038d63104e34bc1de93c6904f50345fb94071ac60bd40b982e302e205d41b59179044e503c0129131104e4a1c6a383b71066029c44f4827983606ac67982f502e20bac6ba8251045a209c0538896a81f05d40b9917919a2501c6b1803f03ca2f32a06d4071ac63564a058d2f281a00e45e683c1278d5036a038d63281a351c1b6817302ea4ffc0128cf303520784668540da80e358ca0693c6a8170114a05540d9ab20eec1d98bcd1a5e00e4a05c40923b1502617a82e302e205d405f80c300860882a03cd5922da351c651873d07722f3494083b11a5d50160708ca2a807094412b5401807202229ffc17302ea06ac0398024a7fb33440ef81e519e6272c6b14d7d8ce635f29fdc1e51ac5036611e80d8a7b705cc0ba93da93971c7c2c384c3099201cc4e553f999e6078c6b140d982ea01ac06c53f789ca0c4434953f59a32019c69253f383221fba9f8c72d0e9d4fbe26184c927db01cc2c9926913954fae91784849acf334c0f28d66a7d3337c0f18d0ca797005c00c858127954f4e2c693d2a7cf196c24053e5991a00bc5f580e101ba2ee40308c0a9a4b34941de93e49a4b34941db8d2aa7cb0ec46a14d198ac600fc1e98d18a7c711c449253e18d960d7a9dec03d277943de2c390f6a7bf05cc0ba836b007e00929eec6bd0d3d4f6e0d4803d00494f662fa867b0d6d4f5e6998c4721724edc6c14c4799a64aac62353d58c5e1a7a9e9c1ab27954f463398484a797156417884c90b4a151c33c86730c3d04e62c28138981333dc6738421181146b68d690d0a793112c36f53bb8cd61ada94ec0110a8d48c61df83b91a492b8e2b18ae2a3a71cf46424d1d8b12474a680c04924052b8e2039230920b014c1cd48a382e605c402381288f7f16948e5402f805e34345f588a302e605c40ba87bf15c64f244828d1d1a0231849dd8c8d253a488c0b58cdf186605e49e5802506da20fc2388d04a53b228c0178d0d15c64f24646873d02e605d494e93cf86d60db41ee53bb97d61efc5718d0102e6130c0ba93b3253b0094017929d1a1934060b48bb901c23232482cd0d02e6130c26481750c86241415e815109020db49dd49058c8634340b984c3099205d4630848508e6241468093bb804a4a760d481ab197a078466f4d0182a60dac1b68d011a0a0f7402e86df02d6112c619490582e605d4481890500492b8e3df802f1a1a130c26493bb19be48bc68e93cf18c2121457183af076e3ffc6824ae388e64a745dc808315c54a7694e817302ea079465e9179008e34046198029226a48529e7c173098613249e6c2a902a249a424047bf805e34340b987bf0292051c15482ad19be4eec26484c309020db40b98175004a4f2e0d493ca8f7f05cc0ba8c610f7e4f3c1b593cd004a06ac66f53cf82e612ec26481751a0247e4619845d0896055c4058807004947e60b981710976132409491f9024d4f360178d0d02e605d48bc93cb83c232f29e4c3af077a340468485631a311efe0178d0d17d61efc66f93bb83c2078c65e803d17711efe3df8d050b26130c26489cba45e12148a947bf98c234340b884c309920e542ba83b708e24934241876322864eec5dc815b0f7e25741ee83830152272a9ddc03f007634043aa8c32a77314d42ec529d8a9a153c680804b19793466203838e9a2b1124487402f82ea05cc68a802f004a0db4682836b1a02130c25d84c90cf219cc68c845b1a3a1204224846f124900be68a923d114615649dc8bb9005e34141e7859c805f345491e88a30ab24a749dc8bb917d606a465e802f1a2a228c2ac93bb0eae4f2468091c50cf234629e4c4bb09920f5433c83910e86117a9ddc1ab19be017c2bf817323824934913839b18c2347423382ad02a14ee60d48cbd0356077c66f523d82e605d491e4d15914600440078d090ab2130c17582f109924eec2ce83cb1a0a44c468a85a50bea151c32993b90c3d345660584211a294efe1eb859ca7770bd417581750b02161c2c28d150492341421093ba95c71cf464648a385ea0b8c11288a31a222fac9df8d01007e2ee40248c3302be012c65e820102e2130c26481e503be4f246868cdf245e1c7c2c38d1d090a31849198473140a26245868105056a2b8a9e4c03f1772012c65e80490976132422f81e50cf234329dfcbeb1a22228c2668171097613241b983ed0836) (ReplayFast.packedGroup 6 0x12140a0923e8df319ec6a880d90df11bee0b882191632030c022840b07b51be6210867b184d042e099867b17b9015602587348053209c0998173179a06c42b287350426011c02193b70012009c02581bd04de015401493c317922e945ea854d077a3c5c225875b0df6459c3da925b24ba2ea43068bd9055a051c0a8815322dd00a637c8c3f17e635a4695815f0896154c014875b0df64f1408546f983c60f0c5f48c3119f2338c915815f08961d6c37d810b02f2322202ac827179a159410981bd04de4edc39a804b008e11840048043036204cc26184c9180e0364917848500aa1be44908c171802308c60683c3174248aa37ccc6d18ca30a463e86f918f1248649084731ada34e4627854d00522e868a4925a9243248406d8bfe924311844908c4b186e1124562492181b62fcc5fe8bed0df30f0c91586d38c1a1b8a02ac4c30992121401393c3174a2e845d48ba317b20d8c92d844b01d6024402a84730df224843694bcd82662ec45e6813317de03645d14bef82662f9c10c920d17b92f9e5d080dd17592f360998bb117ce2f340398d4300d62fba5e6c13317622f9c0b88bcd17ee036c5f98d551813086420580c2980f05cc26184c900de1d649e64be783ca04cc5d88be70012403c6b38c0727de3312603c421179a301a5f3c1e502662ec4604836b035605cc0ba802500d62fdc06d8b1917cd30260f283c31762130c26493ed07ba474a58cc17102ea2c62601ccf703be334a5daccdb03be33f25d8cbb517622f22371c6e324b92fbe5f78d6708422fde60b81e5180d2fbe2c6823f24592f8606f80e117c12ed65da8cef03be33325dac1e303ca32e25d8cbb503c22ec25e6c175253d2c6610c80bc8913159410e81be85e305c45e6413787b20222099c4c3099204cc0a9816b02d22c6409b81ab245e4f7c24282f109123ffc692873d18aa325c6158c93195a01749e4448983564f7c0b4816b02e605c40ba83af010648f4012923306da0a4c15c8489179b21a43c2c1951041122662a8c971856017464984710f090bc62c381d3857a48ca09bc13302d2130c264813703a64f4488041d3963204dc1b693db18120bc40e98489079a5004898873d077a2fcc06e8c1689134f6c64f42f1963204cc0b4816b098612ec2648563007e0f24244923d08be0eac114c66d0909074e5fb8ce2826f2c648988b19026605a417a84c305d604dc5e68083247a2fbc0e986730cf60b1435b825b0bea09420e9cbef247a130c264848305ea0bac17882470bf219cc15881d30cf608a467e4bcd8ab20bd41758089007200bc9308251058a096a09bcb19026605a40b58153181e0ebc0418c031a3204dc39a8c13005d04de26684c3097613245e68c5b199a43e46178cb901d611c42bb8136979b132425d845d0986120c5e68cef18be339c618857501d649ea5e6cc1b179a07845fb8c6d089611c45624c0382e605d460183d8981f302458c817302ea1cf46928d19180745e464f4b19826605a4040806100ca019c58c8c0918061cf2604cc8d18e230cc6424c03826605a4040806100ca019c58c800902d612ec26493f51a4a327c998808f08bd2c6626184c909060bd417582f1279619cc12882b103a63024114c229181e353c6a5822d052a11cc58c422985d6130c35d82291b0e0a5423b8a98845310846128471052a2c642f78b6483a7300c1148c68826704cc0e98c4300c63182621c1d30f4600ba609c21d2779074e09981731866074c62d80630292051c15680990986132404683cd0901074e0e9813300c2019403380631806317c63481e118da4f2c114c42118e9074e09984c30992304c0e9822919460ab424081331826074c1148ca3055202341e68c429947130c2648c6d03c24fac62f422982e6130c264814718da078462f922f24aa122a0e9c173029231b40f08c5f22c231d48a78c6903a6075411e8ca283a7458463a8c6903a608a465141d398d231d40ba81d3019e328e2108c02982705cc3398c13029219ec6404c33807a1cd2609c4c30992304c44b84809827130c26483cf0901302e1ae851c9147130c25d851a912f156495641339146002401c802f007600fc26184bb18160d7428e889702660232605c08d007600fc605813382660f3464d4c0b82e2477244bc1710a4504ce26184c90266120c25d845d192e324c44b8c2a9147228c0424bef82e605d429f85410049228e61987a11146019460582f505d6327c9e5825104ae08645f78c1301ba326a64fcc43013131c664481e1193d310e67581e11aa930ce4518d089817159439a81bf043a4f925f5c5890bf1228e68c8133098612ec264808d010a0ebc1eb83cd009a0184032848323f211744518c430aca1cd40df821d17d634ac61f88971a852fae0d2857718162fac682923b1865310e26484bb08ba130c0998483179a2fdc44b8c1b9a8607846624bf7998207846954bcd987e0784617473584261cd2451c4c90976117426181330906339c6718c31112f11c4225815713a5209e6ac8827075e225c69788a319a200dc2ab8bf7179a0f5c1e68d631a8e15d40f08cf3183631c4926876322863c5c621803b02d647e260dc169247e494a5fbcbf700ea225c4518cd1104e0f740ef8cf31a221c7460d80df19452fde9fe88a3914600f45e68043280a2fda451cd79051e209c1d788a31ac635641e58d4707ae)) (q (ReplayFast.packedGroup 6 0x96c1a6874b21ce1c2415b82c304de428c27287cf011a1a4c6ef815f1a714c6e1828690a63302346f753178cca1aea982c0d51ace3aea97dc50518d94bb6050817aa5d7162433352e3a4e22f8296cc0a1044d4ade1748226a56b12d424152ad8a0e4bb294fccb7221d4a4e0e38a9aa4f749542435279827e0e7c243525d896a131420d525ba24a2fb2922c30521b91bb637680e6a46f01840444fd581763f52916c439240d48ae0509186a4531394188922902fd1d1e3cb87471a1148a6892875c9fcf3f9c8fcc72d0e19474e088811f0049473e0548ffea3671d2c1a64d0989c21714684519f803e03428cbd23304a145e61958a78a2df210c5ec514f8a5649120ecc06f03b133362e88ccca2933f6c7e885ff1fad0bbe17782e105ea3b0287cc0d104a1099e133861e8dc71b8c62150f79112151a874c5c1160d437e32d9278a173336c55f426584ca0092851ca8b036e2b52671c4ef06fe338c22d4ec5838e3b127ffc76d268d3f5627b818c9e2f0c1474c83490e96439c34984e513f13ace31082908ddb1bb43a84d7d849235f41264ead9f8202640f08f889d573ab475581e11d653b361a791b303153b06887922905f53a661948a9a9b53010c8464d8780da0f726c1c06b245d35f603592329af3062c1a7804123d935b6391834c9ad31c5c2a3801f01a52e465238be1172107d617d910f03ea151a6b3c0cd14f1358e18d827d2545356602283929aa313dc7e5840b0315352e2058430836f06dc5544cd38b7e3f5a526c4f70316102c7cd4a2380ca07520f5c6f50e4203a40f580a10362089a0dbc1b70b620c1416182b7069a1d2c3a690e70e0a1a3c349862109a2139426e8d4b0bb62b1c1bf8cd308b611844af8a23087203e403c8a4d026a058a6a7c5e10d75352e2d88305069a1d2c873869309ca27e4182834d0e96439c86c85b10d26138455f4d478862418a6a1c2591f4d348612e8fa696bf10c47e54b2384fa0bea0dbc1b704ba29942e08f9e8d1b048c0c641b7856e0b0c182834d0e961d3c38490e70dea348412d8b2316be3e7c69c8fa70cee3e8c34689f9030205fc050815f02ae088c6ef8f21036e494a69cc25b132e26bc0e38fa70cf63e147ce93150bfe3e825afc31b09ee02ec0c6828904452c8e1a6874f0e421bd43a590e7060a349469c8b5f164601e40e381e70362088c05080e89a730d343a58d33a1ce34be1828cda9a4b336c4e64d2186361a1419f81f119b62afc6798d0d101e348433b867113f21394606818102fe028407c8227035209f40dc90e1099212ec261845f0c3e46544958d109a4307c419f831b0d0a32cc870827d044e204605093a0901f07c419f831b05861a14408895f101e13940c0875d01421884113827d037243845ec84c90986187c8ca8d118be6151a686c1f1063605c405d90e104fa089a684c0ab268d34160fa8edc99fb0ca48834cf98eba03e4310846099ef096c7d34cf38be23b723d6c3050f2e1eb43ec82d319df1bbc1a545af83ea16ba675c043252530de18e8c3699cf16fc8748cda99c713142094cdf8636048c05d818c99b716fc99e4cd382463312668c4e5272133361c0856c998b0dfc2304cc18f1a13948929390997317047eb4ca38446089c0f8825a8cc3195c3308546993f0c741a74c9781564e82644c33325f531f63409196821300cc08446fb877e1bea63cc5931d3131d61de90de8bbf002c2ef4c018ace3002636c33325d92ffe2798bfe98d310e49c04c6583264eb2399c5070e653186191930498bf0c249754c5b8aba3f5201ac0351e2d1b760d386dc8dab069c36a41ef834e07ba62ac30d182d301e1988c0697db0c445f64c4f806e428a625c4dd2675311e1df922a988700d485c4c3f80c64ad261bc4f325c530c62759318881b0c5c0c442818aca1032077c28101dd11662b38458985f0db49ff40078096001a615c31926a530a627c936e984b0f548cf4c2380e63ffa60fc04b1d81306e26a8512982f138c9da4c138a024c9a607c18b27560302090c1210319303626e80ff062205fa603c50525b13016285833d0d6d300e180834498030e2c27b939297c3138c5f04bff82462ff631e845e97f70c8498b46a9a2d21aa25fbc32d25f52fce25984bd17df18f498d4bed89ca06025f4c5d30d412f86054818097b3196491b440d808608740e143ff87fe103426742cd859e0b343c34109889a09cc08440ef81de4a9222cc04908b12f5603180ed02ca05325e6cda91d9a078c7624bb59d7e3b140ef8da88df305cc0ba86f89753162c2fa4ba597c22f8c06d8c04974300248b14b198a1e1b424e5c37f07c1248664983b1192d1ed603591d68e2f00648e746fb82be1c5a37cc1a90086009206cc3c501b104ce8a8869281b3101c3814027904e009c06c81330df2042c9f246f99a1a079465e413382662ee2244c2b70586052a085c0430911036633d8d208053337c9e08cbc804f209c014810b01b2009c33d8bb48da732140ef8c88804f19cc01385e101b2084c39a800905ea0bac8989402804f130c17580270b4a16049ec402781b2042c2ac8cf71806361c0ef8735042601546238027037a34cc9db826f077e360c36993d681b3272c37c8921026643dc37d84cd01b212ec26184c9183e1ed40854921a01e00649e947b581b62fea37cc6730986161c26486f906da01cc92a915327fe) (q (ReplayFast.packedGroup 6 0x4f5619193d4a8970c8c17d5449a4c61314a1f5407a80e1f3aa1fc4ef083650fc20c54478aca1752899c309226551167cf8fa10bfe3e72899d1332809033e00e8017019d510e32d9218a883197435d543f86fe10caa1ec6652431500e1889402a877010409354398c3a1104136427784c209daa1bc33b22554f6e19693da8c77117422f863b071d2d4e50c8bed16a550d62198fcaa86714ec2a085f4a863150c011826ca85f006c00680bea85b006c05f512d8c4e1374080912c8d5b141435652e386064b8aa15c6370e01504e3e7875d01f2504aa14c2ff21b9291e0808a46a84f0c2c66d5425a80a44946254d97860602a46cb8be0a84749c462f52df89e24b7a899c105226517de29585f6a84304d43f0541fa82a2f62a0ec1b71515505627a94149cc70414731541b8bc20942a0cc4e3268d505e2d89360a82b173431a869aa62f0cf498b524989ea1a8434f85c70b9a492260bc5850a8d2cae31b869a93ab03f408289d496374d548fc8c16865f0cbc58d83311655504e31090eca51b010494654118662503e2e0886a8fc30cc432387e1180d1b9607d81030dc9473e8e787d4a81b157c0e04e8b84d618c421d472d9d1648147fe42338b821cb2117c23305a608baa05c63b0c623442a03c2730eb9501618484df020a05fa98ec4e5020a4c72891c31109ca1c248739122a8074cf48928cdaa2472fb489186928e5b029c3968cd0a77b012c02b42758e161cec13a5133a26609e2970c00d002a02127d1c63b0a8d3b2e112822100864a52583c01d001e02fa3d8c37106d6116a315c31f25c107ae2188e74836f06dc31c862b225e0c7c0f587b109ea1a7c90693bd1ce5281e57c80a7145d1ec60f582c1036e18ac8978a0704ba39ca315c2c1058606dc0f58ecb09f20c7c345826f0c7230a4351810b04ba3ddc7d1867b0ce215547ce8fa50c1a18ac3d891c1160e07946ef4ecb836e07ac06184f505863b2c160831f0c721a8c34f825d081610446ef867b07c21c529ffc32d261934462f88d10a7fb0c0410253fb8e5208129fcc07912ed4fd600481288f6b09343da8248a7df004c00480c0a78b007c00880bc9d670c7c31f84f10d452786277841b098a118a0dbcad305824f140db82c3278a1a940f5826f04ba278475953c583d609749e253ed8e46300a9f5c06701114f96198886a83ff07fc34753e3826a2b329efc43927bb0dfc8ab53dba1b61aaa301c7ab0c054f662b285d68d5b191c356464d8d1219329ebc43909de0dfc22d53d389de43b29e8c24d048e4f362c69232a2ef13d4851c31f0c724f726eec4ef22ed376e6f38ddd03c2376a069c00901a527864f090a30e292c1e04687a3075e013403392271f31281e51f8a0701522c1a974d2e91851278603c89e09d971e8c01c801301793a2670a8ecb01b63a229e5c6390d7a30a251fc0a7147d244e48989170049048e31e84f302451f4e19e87d28247048c87653c9807604a29e3c4e301522732294d1f904090736196834a839707340e58528a78b1b447d353c38de21d725b3c4ef08250cbe197833316cd4f062d886a094a32c540538a50a77b299405389f8a767131c25c845c8e5b1c343968202a5e731847d352e9851a406a6cbc70d0dea039606680e4939b0ccc2f492f28de716c49a341eb858207ac97493bd139a174c10c82c30c721bcc1a6874b0e1227e41818be1157d1bce4dd8a2f16e201e427180a901d2365c9d98e750de602341e984610e1203e40be53bd8636406c14693b6939b0b040f5831b058618e48d587010d4613444e693b3937628bc5bc8b7100f203fc054817d21a7434c074539389be4eca13fc7a3007209fa974c1eb0c721c049d6502fa5d23fcc8178e16a5d34e4c0f181e51fc12e4628392e8939b46ac35184d1069a1d2c38489f906062e440bf8be101fe27329dbc4f9225e086435153b589be0c0c9d9c0ff02fd4eb62188f9aa743388481b81df1ff94e4e6f881e11c014dbe1c98d7f008a087a9a9c58d0bed05f6054817ca67b0c445f046db86221f3a319c43f0caa18cc13341ef83de1b6a99dcf95038e29e2993c1c71f2907ae16081eaa5db179c7ed4cf7814233da949c1571b8149d604287a300760612870c063028d34e669c8e0e99bf13cc66f4f17a4260d6a692d29314f13436030927499ef1c3c5f641eb83d62aa24e2c063029926be98a93690d69265e032923284ff004c05f41eb86862b4c92282c304de428c4cb830503d602341a6874b0e9e439c3d589af00f209fc3688dee84ff336c0b8831b0d0a0cfc870827f1faa2afa4d7c9e31a4a2714342833f1a1a165c2d8860a932f265c35286d119ed265e15b834d0e9e1c84161826f2146023412d911b132e26bc4e281c700fa165c0f44eb3811a377a346c4f30d1907769b481dd03aa01bc2434d399bfe07847254cf386520d220f5c1eb248a2944646c30321b928de07c8eb2901f03e4976471580f201f44e241eb95aa34e438a82b703d51c5619f868503fa09bc6468fa721c219ec338867704fe09f47ce8fa51f463bac7bb854b089a183401981b50e2a18b20f5cd3905860d343a587090e9e439c0f8831b04de2b4c18290a31e2e02342d8880f12be28dc03d859703d5203e19f868503e20c6c5f687cf17c2028455f822719e6358c407815f175934e6569825b058609bc8518d39011a446c4af4d398606) (ReplayFast.packedGroup 6 0x5c411b8dbf04a643646b389af086234947634dbf84f604c418b8339057635a4162824f02961d045458a6503663d026b4d205258a061211bc68501aa489411b86d920c21ad2666c13123c251923a0c741153531a62798c6896a713cc0c54b15819e35a2528c0d51ace3b424e2c32109f251ac9a8495f88623b623a0d3e312ed1b76279845c8c0702d408a8184826304c430190f48d5b46f470a4617908206544774603a8e604c22e6c627020a36fa098c1311f4d0d167398ddf01b63aba069c00b01a509c6005800901a1097e97089c4841f00f40424131836e04c40fe827b0b9a096c115833f0d5a1adc35a84b30bc2097c1a2820f04264514138434584be173412d827b067e1ab435a823f0d6e12cc0988617068a0c8c34f434584f6173412d86ad067e1ad411f81b704be185c33e85950bc204c40f886dd0e8216c4554944d1d320d14301874e8e8306dc098822715520284a268e99068a1d2c3848ad317da27e236ec5cd04be0bf436e8aa88c2f06dc09886210cf2185c5f48aa9289a3a641a2874b21ce2b4c3ae89f884bf173412d827b067e1ab435a85f30be208fc35b84c3096612f4127813103e206dc34282bd0e2a097c10782fb04d61a6c33e855f0e811a6e6ba85692539097e2e6825b04f60cfc35686b5047e1adc259813104be0c8c5f4869f0cf2185a12fc27b0b9a096c19f824f0d5a1ad411f82bd0e2a17cc2f886b7096612f412f869b04d6466238ac1af0042005c0a482b08d371c540db81310d36166c3a0425f84f6173412d82bd0e2a0cfc35686b50be617c4122823f0d6e130c25f84b3097a04c40f886850cf2185c755825f04d6488417d82170832106c1e98ddb01b639f212fc6790c2e096c0f881b704be085c10a943f08361e662b3864084bf0bec887825e8e2b023438a84331bc91d062a3836b1192116c99d469b8c2e1a6c66690f684bf06dc33c86170d362aa412f82270ba2151c32080110f324f7212fc62104be06dc05080b90f324f748d987090e722d4c4af94688d5b173413d825b026207c40db865d0ca619b4339874106462fa434e8a510862084c3568eac8e8309ec329865d0b9a096c19f813103e208ac0db81fd0e82083c52886ad04a21784138caa9289a3a641a287490e961c24873941d15a619fc4fc87d104e1294619f8685048a4dec26182fb147f1b64136474184f619742e681b71552513436ece99068a1d2c38490e7283a2b4c4fc94071f051ab60db85cd04f6197416386590ca6096c19f81310d0a08fc3e59223245e4dec0b68015001212fc261826d025e08d49108217287e10c40f58de501b63ac234dc4331d59185e2188eac8b9b04c412993048473173c31a869c826304c435642339c9e478c34d4131a8e609ec19c823306320d7c532827b04ae0aec0db8233063251d419c8685283a06cc642910f0b9a1ad435b82390be617c425982fb26c21a7ca1886170261173613d868504660c6419c81b728ea50740d98c85221e1b747388a3f014e1a842e385cd22dd1b7613d868504660c6419c81b728ea321488793c501861a842e3941e846708cc356c25d21ea3e9a119c2c50a4606dc5458523036e08cc58a8a51036651c2119c52314ca08cc4fc427b84f62b52159c507019a516213dc2b30dba4d442d890fd04f50a6619886470d5a1d0414c44df8612137a13dc27b15511b7613d90f50db9137e26f92d084f70b1413d547b82de27e213dc2b3063209ec96e947b18524d44630912f25d208741af833525be19e4a29801528fb075493a902e84f70acca3d8c2926a2406c89792e90c4216c407c80a114ca2a2c0d9827aa8f7148c36e547789e2116a13dc30704f50ace56982b30dba51dc87a90d928f60c149fd8abea8f70acc55454798ac21902a3bc2b315520cb4a078a64a8cf13dc08a9466a1eb2aa40ca89f89fab43d4603432f8e521e92159cad30dba3f5496e82b3065e51cc86c8a79157e17a427085bf139a1f4430380dd059643c2a39c2c50a450ace15c82b314f2148c2f490d9157e1f441858a8aa7f7179c3e84fd585762a6c532941115a51f3e9fd87a88dbb1b7456a472d86423f52119c1b304651b76a0e872d28522aa2138d40519621394a0386930d222fb43e78f830b7216cc13880a3014a0b6c36e875f06fa4ef47da53f983c640da090c4f3064202d4090533b8256257c77c50e98152434c5f04aefa3ae4f42396c2c50e5a4b749fc8def0576288c99d8a9a948f078471e49d586621ab24afca4713aa257a523c0fd148d1cb639683431a411cb6396941c940f06cc7c1472d836e1cb4503825d15f206cc83685b10b824d445c14a07836e0c5c503935128ea16c415d8f8303664f945774a0794ca06dc0d99471014244ec874472d836e51cc12e8af9140e06cc396547394ca06dc0d9947306323e0ca3ace4f23c61a72a39c1b3036e3e0ca3891e319722942a38ce7d240a3e0aa37c1b31eed51b618c92dea8d708640c6546985fe09e2a33c0b7030d2b9617f830115c9519686c8b5ea8c7086412c54618e92517e87193fea8bb0c1434953a7a25e4eac60791ed274d516e32a843f090118662c78618a8b317bc97f469586161a52a2bc0f904f15156005801b0259514e80d93ab02595146893924aa1d3176c7eb8b97a1d22e5c2e18b14a1d316fc8744be986462fa2a27cd6d18bd513617f83031431))))) (q (q (q (ReplayFast.packedGroup 6 0x347a60cc0d91a6a35dc6c4802b0aa23cec3b19143238a00d46c2828f18912fd660c93d917fa2fd42af86890d0e12e40d485990a8e1c5c00f8011281a03c48b785e729ba21d434185bf00f2540e1618814a9bb1a243429516a2df1a0c342891f129224d42df8d3108961124622828f1af52ff65fe867b1a452ff660c842e97eb2fd401e83d722de50325fac6792a1a2f5c5df855f072a03643448687098212e426381a90c86116c240844908de2e2449285990a8d194634486830ba903665fa80d9277a0ebc83592ab17f9036632880d92a01306626584b927b2537420d4413899612e420a810b08252ff625c84c717f92fd65fa865101b22f2c1dc8d4497eb036432883c3076e2f0a328c0d9007a540ca0693bd0ca253fc6a24651aa064ef432883b11a05194606c9503277a00f4a0681bb0ca20184108951b076630645fa80dd1941546ea7f8d2caa070ebc8b7c2c3011919461d7916e81b30ebc32891b301b153ee26584b900aa537c20c465187865464a8d8d2d075e41ac38193bd051635ac26386210512498a06cd51b177e0ebc5e394fb0b162f4c003856b2a322f2c17b82e501b21944a818224aa370ef4a8c83bf17960ebc8d955198352157c60b55178bea35daa49c6890d0e0db4a4955158d0a17d2157c6870d0a16441578666a573011c95c551382c2322aa88c3b31885543e3388d72aa1b2f6c3378bde982f1a24343836d182d542e021821123d95426a818bd29643179c590550787da0de29ecc6890d064f62a82c6890d0a2ea2a81c6890d0617fc5e793d984264f62a80d501177e0ee4693550187620efc5e150f5a71a43d2a7fc3b7077a349aa7ecced00be3502a7dc6890d0e06a41b5856b0a8d53e62a6854b1a6d53de835842b1afd52fe18c94bea9eb01948b754f38ace4ec2a78c5bf026553be22485530c5953b6237857b0c9d09561ae82549eeb376c0f281e31ee953ae0ca8be098fb17a463e54e9861e170409954e7862a448a99cc31f09d64ce20dac0330aaa06d2232c06300761192a72d4e529ce38ea23ec47d25dd539e1df907ca9cb0ec41dc8e2ea9c70f9420c54e18cc6051aa6fc211000d53761088da8a39b15fc8e65029806e06d2802d005089240a2a6dd0cf033249c2a6cc70929af1e4c86854d589d24b4aa69c4e926995346273845aa99f03e423054cd862e2d4aa65c4c5096e116aa64c5092605525625e8518a8035254a0046a98a021aa2a63c4ef08b553163319254a523112494853f5802a4fd2a61c4e708b612f428e54c18d9230a2a5fc6cd0d3d4ec627390eca4cf4ec42ea868924cd50861309420a97b0c64366835ea9770c142e09329180552e63659360a90f18e4a4354b78bce434430387ab0f2951b6365946ca96b0cfc35a54b38b0a0e9276ec5c71db952c6184817ea95f1bbc1a653b786464eda0bec4e302f9476e8ed8f9aa70313cc9c045df82e2177a11cc32304714ab619992ac98cb0c24632523b85ea009c2d882e30449016602c923a93870d8c4e1413389ae04caa56c48d157552aea558b69093626caa55c49d093226daa4fc303293d52a641081930fe51496331848081e318f43d88525243603c423054a789ae136442454a58282493aa51ca91180e2ab2a50c4930932249209dc1ab0275527e9388180a93b38540ef902ca8d71574a35549b8a0213f456854998ace0e4aa4bc7930a25525600980090179524e2c98546a9232b3ca47c48d159152362468aa49603263c24e8b009ab310446ac548b8eb2120281fc1e503be40faa44c4c5096e117aa43c31f0d451aa63548512a90b140419691b0a907006c00680c0a8b306a4a2c548189f21a8aa3fc32d18f91a3618e868c9f3b377c7ce81e31f0951c68e9834ea8d701141c8546586060602a2cc1ad0441515e26b84d3125d513618281cca86316c4013541f89f244bc04a8c0ea83b15741c8541789ae134c5bd5409946602a45ba4b9b9496126c4b149dd93ba26dc24a8b7693bb126c24689b893af27744eb84951735277624d848d13b94f8e89e8690a78b136426a84d314751ab63568f9aa67719dc14853058152279a978c4d709b2135452041f5863607d2968c4d709b2134c524529d8ac60e2a6acc5631ab146f6a04802e9ceb3ac473a80db1bc946ce033916f807a022287bc0ab014e27ca85cc03d246d2c8e1418b22a0db143c8d0506189ae13545604265863a05c4887826505f53e8e378834c9d8f2aac9b38aa29d57135c26a84d3172539c628791e08ddb1bb41a64e4f802a002409746318c623e8a6dfd3ed18a92cae2788b2a9acf0cb456a4b1b815a170c58d4d4798524bc49a84d218ac21762528c225008e4c224e2c4bb282e009a13dcc6d222a336a11bc62128ad04c611b8131036e0b0c8f0413184f604c419f823704b62942098c1311a4243646a389c51a4204c486c8a8b18c208dc55482ff1d322b4c666c6f7217127164e28237057a47824e2c9c50262359c69049c5846e33340988d21064205c413d868504b607c417d89c50262436411b8aa915160bfc1a6874b21ce42e456949c5985203bc4e24d67a1b24eb2666c2371a420af46664d21846e04c46b383251a4247845458a65036608dc12e81311ffa41b40dd9467172d359e11b81311ad209745458a651a4b06cc7fe4d219a4208de160827b067204c418b835f057609ec19c8131062e) (ReplayFast.packedGroup 6 0x10dc43d4bfd86221394a788cdb0b7e12bc98f48ff97fa23fc1b585150a2e3254649910497fb0dac7d54b19885613a458c4bf1836e23225edc70921ce33e436d4bd7a24a4fda5e3c70921ce1b6c227875c977f0dac1b884e717162e4e22e8b8d8c4203e49144b8b86d60dc4a684b878d0a142c8824b1986de0dac9d284150b622c0e050925b27ed2bfe224844b245123fe1b58fb48e870db41b583b920e91a6e151927c8ca314ac9dc461980ca1d0a2fbc30f0b82135c349455184a6539a018c551006117762ee8f2508e63ef22eec47108de3cc22d0c5a11dda112477a45a1889a112c7d845779f820edc7db45718b4a17dc2ea456989d652fa2a4c04b000230bc08340018a9200049de856b0972131c1458c4908be35fca7d8d0a8a9300049de828b00024ef4003856b189212e4263845f29ee35fc39682c10d061a1436882c3234232da155cbdb08de2f0a10dc311220e4fda078c3c92215036628d86d080030004078821b01b215241558d448a93157ca8c8bc307ae49842b88d4c81b3086c00080d90ad2351206cc5492a32086c69680d90aee35ac62384490eb6459c6b986830d0a0d743688ca10a1e05842534549aa32343c10dc0010b42086c69395051a69086e2d080f10bba186410d85490002036425c86830d0a131c5e18d531a0e00f42bb835d24a6116c64c86d118d654442878159257630ea30cc6192a0a2f4a30cc0d9079a4a2ca6e45dd8b4200042ee8d4d0002341c8c781e319d1177601585a101b21a0c34285772a0a36146c58d1706ba32a436881610a1e4a422d0c0f10bfe086a2bbc6870d0623fa2b8c03d0bc2036417b82ed29ea48dc6748c1104a208b4538421b8002086c6a493d91a0d15a633d8d528437546410d8d6527b2343a155c4131795086e34486851752086c9ec8d311aee15c49ec8413179e00ac06c86890d0e06a40f18cf50b2649543e5869b05260aac6398d7b000611cc9234413879a46ca10dc1a90436524c2b28d128437036467081e31b120f3409bc73d191d03c63448683082603c40008d412a32355c09b8ced00e617fc6ae900f1a1504de0008d41026e357c694821b2a32355c34285ff0ca1086ea8c8d570aee06942a6836306da036434484cb0d0e0be426084b90352186462485471ac230f42c5860d188616846ae413780023504a8c8d5706da1a2434381a90ad2151c2c58b188003000420985dd026e086c5f88043037e342c342950b182a1084328d1271ab9086e0008413043619446ab8aff0bba04dc6ad8b0305124b12581c3ed1abe12e434184c7187a118c2278b030b822e4a2eec5dd1a1504de00086511aae356c09b8b198bfe357209bc001026e2e1c5f84137800219446ab83950d120bdc1728685014208948b78ced03c62f1c09b8c1501ba327257fc6890d0a342c2ee8d5b0bfe35748b78ced03c6023c5e346518002104c2af86510abe086c000839501b21a2434381a91ab62bfc2a385830b0e3584a7e8b1917e236a45c3c2111a152c662a880310eae47049134aff8002356c57f8d5d0436157c2098685163233ac5f883ed0bce247a58cc0011a152bfe34485812a29177634486830aca084c2ee4137807a018409b421b800234a2078d4471ab500c6018950680031a1c34188ff01e2086c6968001179635ac623875723823ceca878d6e8437000410d8bbf03c63394681918f27b234d42ff8d3084371a1c341821b11ff15a4147828b2766190210dc0f100020e541ee84b9098e116c10d85b10aca4f646248d890d061a1461a86fb02be0b1463a8b191a45086e26384b908b603c4000839507ba15d41b280d90436346c6898683089223fc5c58bbb0a9a311c69185b30eae19c43ce860d1a3d086e26384b908b603c41ca800107ba0364342821b1af62f3c22481e3171a33d48c785e71aed086e26384b908b603c4000839507ba086c57f8bfd17ad2bfe06c84cb09721a0c2248b8b0b8216fc57f9353170d086e8c795090bfe463c6c586711831000604780f10972131c22d80011a5a35ac2a980d92a22310401a875b22ce086c63784712429000626384b908b600f406c857529f2000469b8c39249a494c63d4c3981b21d8c8a180352a223132000c001187219c406c8575249a1d8c8a184c70972116ca888cfa9873000434486850436546c2ff87db18ed0006a8e84c70972116c69d8001089211346338c3902d24ae2000d51d1a7600f40788c7f0002494c633400188de0364631877f0efa450c8e091c50002489a631c0d918c64a2263fd25318fd4a2601e80d92512128a631c6830d0a018c63f846f18c6127c33e850f06ba1b4269dd4f90aea0364238924d0ec61d948a191670f1634ec2248377093e0fac8bd4d3b9a763394306829529d954762ba80d900ca488ca8e924d0eca1e2ca8f8449089a34ec61c860d29da0a4c4cb852b1891547e01e80d925124a62a8ed4f92446019401e80d924a631fc63384492512001623780050dbd546e63193d918e5545e39e8cb6aa2300f4144816b2a1b4b8409654dd8e7a32a29a9c2110835463e344868522df08fc9a94d89979e4f645dd4cfb9b1e34fca888c529893011c8c74bfd83c633ea5fac5e7127903c65fe8bf5189213041ca84c70c8612042af86890d0e12e40d485990a8e1c5c00f8011281a03c4681846f124a112c2248c35051e346a624cbf50ce6)) (q (ReplayFast.packedGroup 6 0xbc429f85390bea0d8430085310baa15dc47080190e7a03441eb85e7123e14545e08743104e441248fce5501be3b82470c011003e13b428b88e10bce43042df88fd07ae395405f80e11d3d23862768595123e2bfc42747438002165430785390a620db41b585e71a9a34d46bb8cd50b7e313c9df875722422f4c8e08f3a8c030d84307842b18310d86447853f0a7217d429883610c0217544378be3215d180629f85310e8643642eb436185e216541b087430b6220849fb87d50f561804437c5e711290d8629f85390bea14c42ea88750b7e21bc1b0884e90df21bc28d850905e2148443a84e10b7e13ec33f816f27ee1f3433a888117160f8c608872690df0bc427491e90b2a21bc470883115ff0c44673486f8aee065461a884e906b032c41a47858a121202178c60f10de2bfc29f853106da00441b5801f07b210ac3c285d505e2238447a85bf104e2efc3428b870dc613b405f8b9310612efe413853f0a7217d447d85e7218235dc37142f1885614fc29885d505e22f5c61a8bbf21f930d618285e70fa221d25ebc949123e0c142bb84e10b7e0f8c66d8747032a1f54458884f0eda4dac3b042f18856223c342857705e22e1c37184ed17ad1e1661888950bce14fc1b5836d07b214e461885f509d61a0c57f836f06e230bc17884cf0dc613ec434832d0f0a1aac9a887e30b62445a617cfdb194e1b8a60cc9070e7a15da5fac5bf21f92f5e00c801f01a2223c008801f017e15dc5eb8be38b7e21d25ebce9b01ba3b7a5dfcbbf12352f1e2df85c111492f0643a8bbf8b7e223a5c9c0a91d352c66307886e95ff183c43782c506da0064008836b010a0f724a0c2c5010924de284848292430cdc8e4460f802200641d780890c1d245e276851c8c1f0ebc29c853106da0dac307859d122520e6011801106d60dc441c812c92270ee41e183bf20ed244628684ce91870ec41db8e26916b18dc487483988b613cc0934745881644ba307c60f11860dac1b683b1077a20e4719460f9186183c29f853106da1d1423383b1092622d4617890f122e17544a085bf1c69243e1b5837128ed23fe0cb80ca8e8b230c307853f0a620db41b58371076223fc45a8c2f08b613c42ea87451c6923fe1b688c307620ef47198e3906d60dc447f845b096619cc24048ff91862356224887a91870dac1b683af0a7214c471183b70b3a389a45ad4a1126e123c49548398cea53923a2c9110b7e24e2073c50d01cd183e1b5836d2a02183c41c83b107722ef43a248a3877a38ca41cc60f06d60db4a80883917821d1241cc60f06d60db4a809231077e1b8c83e47e98816086406047458dc65392292c36d06e2149236fc44b1de11b561b58fab1f863f1c2df8d148aef032c345853f0a621b7c2bb84e909da175441c85bf1f8515de36f868b019614842bb86d50e8a2e1c29f853906da0dac7db851b07b217d42848fc50cde3f242378bf48ebf00648cf47458aee21ba3a1c4e927491b7e36f85770d16032c36a883509da2e1c485853f0a721d0c37185f525d91d0e36f85770d16032c36a883509da2e1c48587318a7e14e43a146df8d16032c2bb86d50a7e14e421586df107213b45c38731123e1d0e2fa85e719511b7e34580cb0aee1b54215853f0a6217542df86de8e6314fc29c8b870bea0db400c801f0dc63efc7ed842101a23aea36fcfd7194a1b8a36ac53f0a6200441b5801f02e2324c41a88a3085602fc41c85d517c60fb4413457786da0dac47f86d5124215da36ac36d19320ecc36a8ca08aef1b7c371836d0daa15da371c36f06e2145428b84ce8dbf23fc1b683b11f7d032e065836d06d61b5436f8fa9076e3eb236fc0cb0762032c1b686d5077a3ee236ac3af0a7214c42ce460f8c1e0db41b58e25076238c2307c3bf0e8517965eb86da8733071c707422f89ca4c7c9fb40cb8dbe032c117839915fe24aa1ccc6df15fe21bc58c822f2806243a117cbbf045d0d862f390ae845f08bc0658912845f0dac1b89157171a30ba073c36d06e24f9a065c4e521a230645c986df06c20dbc1b587910f261e543cd87310ee61c248738bc70dea1eac36d8bed0eba4fdc07c80a1006218842d887570ebe278420d87e9097212ec66085b3014613fc06586230c1e230c1cc80cd0bd608bc07381e30c110e66454831102de19fc45a86d50aa2098c3a288e706522352065c5530dc61e7437285e501960e642144c198dbe30643c9870921ce2fb41f693f6983313948684bdb86da0dc444093e711292e4e2728bdb0a2613ec5c94bdb8dbe0dac3c98bc717b6243a5c9c36d06e2144c27e850112224f9c48f491380460064008801f2806244a36fc8ff06221394011801900220dac00f86df17262f6c3c990d112260f8c5f08bfd81524b2a5c9c6df183223fc5fe892a8dbf306447f886f09ca0dc436f875d0fae1c3c3bc86db01f24f74868892a8dbf0dac7da88ff18321884617892b17260db41b886df092a249433884808dbf30643108c2f0dbe202a617c4ef0f611b7e29c836d00320dac15e867124663ea47d98f8700be1b7a60cc8ff09ca50945f884ff0a261e4c60ac70921ce1b6c226875c9727139425984fb1726144c3c9870921ce1b6c3ae844d06de0dac27d84e509662e4c289879321ce4fdc2d8870917da028420d8bdb17fb2ff44874b9391fe0dac1b88bf1284a24ac5c987b09823) (q (ReplayFast.packedGroup 6 0xbc444488e1112a21d442c83330bd244742d885bf111e214e27c94b886db1fcc002801f00320344178836d21b210c47588fc508423eda414c50118d920961998c7c827700143f9853902760cdc12981f1057235f209dc0230032004400f813a902b0cdc129912a9017001415d87f30a720cdc0f88d7c8fef20a447f88b686d71404289400586d60014410436b85e2222416280050fee136441287930e121e4487194a906d64e4407388b118ca226c26c881511524c3440582c902ff03e40bf482585e22224162800529520dac3f9851309f6126c47e86c119951fde3fb939b0fd90dae00282c505e222241b5885301962094431c4ff29d1214e424939b11590dae0ce892b06d520d6164930c902b4e4c164830d261a22c2062c30d2725001606282c5000a13dc18b802300220d3c160812c818b0bc421880c48c1f34e40ef81e5208d105641a8f82800b13cc0b88005220a51b420a82f1111213ec42994e9111d105616282f10daa22221f6ce791efe08047e9436f8a0213f449e40c5858a03121b5c84903262052062c0c506de2c641b6801906d61e8c1ed436f86de0dac20a8863082d031658c836b06da0f64062867b0c1d03161b5836d07b6496404c853f0a621764365801106d6007c9a890b3018a0fb44528e928c1f14fc29885d90c1d1d7e2e18c888c1f246c85940058c1e1a0c34282f1111214fc298836d0bae1d7c450800512712286450890712161cf4492c50129d10016341853f0a62175c25c8925000a4f3c00c84b905ca0d3c0b592748bdf0ccc2f780cd1721001633d84c1097219e40024939923635243f98d7708423072452c201114924be06688588e87527404c4005800a1d0a495c8ff0fd9218e29f853110c6176248dcbc7115a170c48d492580220dbc1b5801f017a106a490c32b0695247e18a92e492030b2466d48fd85e2222428088b5126923c61868b1a8dbf1b7c4a448e18a022252462c00105ee0b9412982208fe714fc29c87f30be922060d0886890f7094c490486389ea175a3d8c4f30f6120fe0cb88208fe70bc407388888dc7205406587ec81cf0dc407388808dab06743f9437186e20684162886886e30b1436a88b510f60dc436a88b511c21b8c073848d107e23b446287090f26218c28948c586d6501486788c5089a112c31c90908dc71af436ac6d5111d0dc636a83710d7a223a1b8c3710daa039c3718939091a24ba371c37109f21b8c43d48e189b2134c41e48db8d7a2fa2440c7f3092a220246ac76d0f291f0626c81970f8123269a883251aa122fe31c86cb18510dc608c837090df02849a346dd8322513a1b8c36b06e21b7242fc3250319202e1b583710c7e13c4231475b860a4cba37bc30b0dee312a391c36b06e213c422e45538e4605fa1f6d08507da3a4a251c30519e50016002910506d634f41b8845b11a900161b58d3f0002337401b855306da354c29c801906e2183c178845b238a11243ab875b125647048b380051016125449291cd0a4a48cc67f40058c1e0db46a9836b1a7e1a1429c854302a600142518d9308ce0af4333474386de0dc46c68d8f099d1b8e1b587430a7214c400c801106d6045c37181c1200a0af40b59233106b37bc0ef8f948dc711142a181170a62190400f9351064a35449798c0e8dab1b8c17882c511e2135c36a836b06e2032c418938111ce312c3eb877921a223c236fc0cb109d1b5630786d5106a183c37186d511b622fc206811724da1b7c48047439f6a112c77c46df8c1e23f4345853f0a620dac2ea85bf0dbe3eba36ac74309fe032c42f882106d60db41ec868b0a7e14c41b8938110de3f2c2ea86750da9217e06582f110be10c2437d26d21b253a444d485f90be49b441046e38dc60d32421c2f111111b8e16182f106d60dc43a590e710861b8c4649381189624aa371c8430ea21de43a590e705861b8c1b884d726361884903851309fa249462588c490871d443bc86e301960bc4421883f09ae13f4289486389f6140427e8bda8e870bc45f846e38dc6039c43187431129218e18280cb05e20dac1b88843270224ac679874b21ce312c5f847438a02135c182873199e61d443bc85128dc70db4a5288628aef23d408e892f0936540a08ec36d06d60dc431e921b17fe1184259884901f2047486788150e0e1254871893901ce12044a486430a024d021b0c4c30a390bc639882f116320f5c1b086830e622c6421586e30a7e14e43a18c310bea21bc2bb47af8f5e367c06f8e608f5f038406e8dae8e870d843418731163210ac37187430f5e14fc29c86a50bea006400f80d10bce37ac73c80db1d6d1ebe34186e30022007c06092f3017d1d0e1b0874305e11dbe06883f88e8713ac3a182eb09860b8c34f93bb11291d0e2758b8711291b8e00c80110dc647643a14731a6e60d861b0901506c2534c1b087310a7e14c42ea8011003e02fc178842f07ae2f043b788e10ebe1eba470c0dd01be36723d7cdad01c2397a3b7c019003e39dc6f480db01a23ad23a1d131174a2f9c5d1473182e213b45c3460184a644da2bbc2f10a1e183c1b6836b211e429c72a81610056014c9488f79218e19ac86443618a7e14e42fa82f10b2a183c1b086010aee241c4a4891b07ae141c2f3876f0f5e1d0c3988c2e8f5f2f445e986e28edf3f6c72a874381be182497f876f0f5d15de44a801f0c1e) (ReplayFast.packedGroup 6 0x12447cd6d2721222619193d5047245142e485468c2716248a285a50c25220632e8c0490eb03f46b6817a90d301b41d348598b4a162c2a346158c2a114432040d78a12035a427c31927c1212680892ce9087163411f869b03ad169e0228d590726159c35140978b4e025c1f44005800a43ba41fc00528e107d600281f484cb0014132483d800a474a318c0050c6120e6002924890630014688481b800a502a405c0051d810bbe00282ee900300145ec47bf800a1efa3fbc00517f519860028660821f001408747f3800a45623f6c00526211ec600291d08edf00148e54613800a184a2a3c0050a8d009600280248e2f458c29a83e88df3143432d86b28dcf1b9c6f183b11bc11b9e1df83b91f511b8e01f838c8a87000464342af8002119c237847119b20abc62e4525880e435a251c4a30b8216fc57044a3968a170c57344638b0e265a06cc5e7169900d601a8001098212e4263846301b2333c2518bcb0a4a351404683ad02d631bc2418677058631042388d6b08be09cc2268b488a4b0364231803509462f2c37195050dce0d741d685250a851b9e06c84631a1d1b8e26084c71dfa163c88583ad0909128e0008ccf0d061a14687835d0da219c42878ca11ade058409b8d450946156e0ef8cf08947130426384a28a870bdc176825104b504de02983b91ef1036606c85430ab633843718bbb026e05a491f9018826f1be437381368df3019401646e383ca1b8a2adc1e10dc5150e37181e1006a0d74341868501b21b4428786710dc6150c2ad873d191607945d780650c3202346168153005a4aec64a455b8982131c1db83bd0786156c37c84a317851be6032808d02d200b4373c52529fd156e6748ce50ab62eda371c001190e1cf400083b7077a0f0c6638cc30ab62eca2a1c6770a851b5600081e303ca32ea2bbccbf03c233822a1c0010a9e152c66b40d99a1600d426084b90d061a1406c44a3a4d2128a06cc35d01b114c633b845e8a4b130426392230947121461144638cf600d2227c00119c232fc0ef8bba86e317ac2f38b2886df17ac5904035800233742278d5308c635cc1b78c53094634fc2ab83b1006a1d5c8e0837119fe14948e644a3800a113c6a984631ae615743398d930af60dbc629800119ba1a2434384c1098e120423785310946240c3b28547241e161c67f81df00be2f7c01f901919060a54932453188c635cc2ae836f089e354c25c84c707722f7c01f919307211496339846f1b25128e8e6839b19fe017438f8c8288c7113c6a984c10d0a131c1db84631b16128c6c9848108de179c5c744a3800233740f081e519fe488c5ef4463800233742318cff0946488c0f28bde894700143438689089e354c2318cff239616340d583b70b2a13042638d93090211bc33e86310ace2e2469f844b06de314a231c00103c23372227c00119ba113c6b981e10945113e1b78c530a4a364c0008cdd05ca12e434182f3098e161433c8d8f052209cc2988d3f08c6113c5a588c1182e15646c0860d0aaa53bc3dc86e70b8240a2298c00518a6000466e8d8f04e60bcc17282910d121a1c25c84c70aba151c22f844d11811496a8b85251ae6163c94786890d0e019c38b8bdf0aba0efc69f45258b1e14941d48bde8a4b00040f28cdc894743cc67f4371a1e6354ca8b800503561a2434383b7076235cc69f85870aba151a1b7c005000233743448687098212e4263917d17be07940ef8d7319fe06ac38f85871906151c33c855d1b1e34fc22d867308920efc6c9848508e62e2202bc04b000e42c402b40cb81962992101c1b3040504764ee811c85e3001437c802e82770034908411d96f22dfc24889ba81cf2c3c24d898e8197279c0cc8a5a8023279c0c98964800b0bc4444801106e2032c3a48005069a04ea065c13b28be2252011c2ff068d00161788889000a2202008c84301961dbc00887ed093620f407386e3109e529c424830506dd00463b7802300221ec441c901b0946515c073811d065a140436a91b089470c1417f88cc804700443d880e7023a1dbc18e802309f21a8c2d890fc86df140436a85130f361bbc0e6876e80471dbc073811d065a140436a80050aee515c18291b080230044310876f0daa001431c863d0aee515c98d87d70ef24342008c6210a62008c008854306de04b480d864086df22d444780e70ede1b5426b931b0fae1f643bc86ef09461fcc27d850106de149446c47f38daa144a3b7c6d5019600144008831092a126c07388ed11ce23ec09188b50f62140445e88f50c420c2c26b8723a2a21a42371c02300221c8c487863f024d032e00280cb0dc6200424d88e68dc7032c0738197023a1b7e26c853fa1a214e63cd86ef003d047640d849b1269032e0738197019613640bb8539060622d437186df065a508c08e88cc8a7300140cb80cb116a23d21b6c2ff0691060e28586b282770014434401f8606073200cc31103050016178888901ce00143f98019003e1dbc29c82f1111204ec36a836d0fee1b2c41f436d85e2222409d86d506d914e6178888902761b5429f85390a62150c4058b15086224bc758480b9016001241fc00525ba2fa43fb48218d962fa23fbc2f11112529c36f88250fed04ee002813b1017094c405413b90b204ec1788889107e039c17888891042225426c882482770bc444480e7000a43643f9813b102a)))) (q (q (ReplayFast.packedGroup 6 0x2262221c05b0d9e148415d8715106614ec00781ad002e00842a281af003a05c427692c3088622849698ecd08121304333814d125e0bec8a99433010e0cdc3fe86e71e5a46a4401471580b61b3c4a481ad035e0c5438a81710886130417d8351171d1ff62ee83708e2b016c3678315129206b40d781a90a421c54274851d0982130c17d835128b2102c10f47158a8214cc0d681a9160e1754113451f81fa20ea05fc8330fdd016e28f86c3106614cc00791f50ffa016c8f280bf10ca1c54904842b16422ca41c940bf8a3e20cc8fa805b0d861ff429d8533001e005c1c8916316521c54432405b90ca2524419851f0d8647d43fe88c10a76003c00b802116361c5405f84e9241210ac8b18b29025a22c41a790d905fa016c1a588d317a502fe419800f0042007405f80c109da0c841a7812d0cee4b9a38ac71510b51ff63fc87fd2852205a467c8dd03362012460c51f0d8650cc00b801d01a206ac0d688c1119e1d84960825905ba0942467c017003a0344419800f23ba233c0428e74919f20cc8ee8021001e049c28f86c3116219dc23048c1802e0074068851f0d8620cc4a485410a66003c0d491db0a2a23045c7822323ba22c42ea83452402021a460c1ab002e0074068851f0d8650cc125890a8a3f06ac0d68017003a2c64221850b01a250cc28f876125820b74128890a8a3f25244198b1909da4b4c221850b0a3e2304479819b0fdd23065d185208a3f148400b853b22a6003c86c892f0812021c28f8865001e005c043853b22a6053c46094e50e2a200a28fd4e50e79110e27692d302e220cc00780210a8a4b3c28f812d0f92110c1a782e506420ff61fe84ce918322ec86e88ce91630084419800f024e252429985450c82288c45885a1072610ac1c848b191c622c44604b8b81a239d2511c8331446201a425c5410a76212a58cc833129214ec2998b190b3a24bc2908b8b11020b1a5c5c8f317462d160cd81950fd52c66419800f002e02140d581a9119747745df484b8d6e2c64359484597162192419cb93129206ac0078017035220cc425884511420b14465825d125e02249d048458a8214cc2eb81a91056211441181b3204d212e4198b931292212c5a282c510592d16419894921b2228416288ca90970d0c40e90d91142232a419c6c30d9e2d145c989490a7614cc0d5800f002e06a4465842b0112167441990d904ba40ba419d433109620cc2f3807d0b2e3912465c8f317b2232c4a28bdb85fe1b825ecc891060a1b8619686e091e722ec47988f711ba179c18587d097a7232ca148944974b14ec29981ab001e005c0d480890b3a2efa5a2c9491116148436191e9174a2f4c3e690e3168a2c6c986889097a72f4c5ebc8bb284e23725e9c30517a3336c4384ba58a421b0c5c98b45103a224486c934f10a12e4e5c986c3112225245c986cf0d862e946468bba978f13a497e4bc18cf62efe7ba8ddb1f16077c7be4bbb8a7614cc0d5800f002e06a447988f728062374a1985e71f8a3e3c7bf842b03be02242ce8dda974b2e4c367819510c92e4e2908ba3032a2e4a5d1c53b0a6606ac0d48f831f2a07840ef8fd1277e37ba5c9c2c510c92e462378fbe971f150429990d906421754a2c4b8b832a20725c4c6c326c52e1e2e08850908b21142e08822968b47a443248d38e921d2c87190e711a6312c5a248d391a64d744984b45a7fe233a496c4e7269908a62738439045243b2458c92d107622c44984b298a12005c010930329c2035a590c53b002e45fa38ac87d16360bfc1a4874921c6054c0d588912842141497d886126822154321833b0e290a6e323829a96370cb44484b19867e17e257fcc4b0de20db2573c4e70a31288e4a487f9102650943f5499781fe040441549498d9213ac0d58017003a265c19293510b6225249a6851d0a42062c27d840b01a2303ca198c6104960b14448885517ee21924cbc99712931b2427592d312921fbc43b849110f92826215851893bb003c00e80bd17d22c1a4e1cf3f1e71265e00b86c909d64b4c29d851d22a6130c9a6885b0d0606b40108545035e06a443e8891132e0bec1918851057a21840a886670366191c79f900a932f2074007802105ba4b7c34f8877025e041415e889110fa14ec0d585450352218433386470cf23c0478981e11e0d252636484eb001e008431b9389024e212249ec6c9260124e631b90ec926b1434a21492f88561482495c1710d060c94887491b819a2152487c5c11195226644c87f501fa208a02dc2bb0526097402d490b9216214206dc0db1bdd242e42a8733112119962e0881280b706ac7c281a91eee06ac8df800f002e077c6ef92530112021494b92811e420ebc0b58f991f2e016c2388eeb0aae270a14dc261053510ee332850d087620c48ca4907815602a45044903886210cc1e8841a8f7f09343df824691ff230c71148fd8026002405f48fb8a060e5c21448f583f23b72476c5f32969239e36188a091c3142446cc6c90a3914a605385292739235618293290695233628586c706721ada2a9c3030aa6007a45ec70921ce504a45bc45f1a02116a45ac51311aa0fba458c32d03220bfc2729422915b13e49a88c2911123482454c5b12971229638490e70db6440c34846138a1613ac35b86130d712286276934491370aa451148958a1617ea041c08301020092002c0950082) (ReplayFast.packedGroup 6 0x1af496f477b82321cb230bc637064a04648d58cc508c248e42bb443d86721b141274427887a1172118c32b095212ac21382310ef60b2c67746138d7e184a2fcc6832895173619f82fa8aa708ac2a0853b0bf217ac7ed40218aa6185c2e681ab1f2a06a47c1833f00423f7c0f086731fa1008619d81a91f0606ac7ca80170042210414a8f33028e05a40ef8dee90830cec2a985e711ad1f8628094f08aa71f847ed85530fc31f8435894328feb150429d833923bd1f867d385410a76090c2fc45538cf6154a321c769268d185e19f88548b9b179c45c41c783561f8481b81e120d100be2e6802e81cb17a40e3904c817b219405e87f50f1a03921a0c26128d1039630b912f014224ac07283010c2e24ac19287f50c86214486c834127590396193834b0e921d3c87186f501ca21549ff833f1121185e30b881c8fdf18e4380461790ca210405e87f50c2e136418187ef29b206023f7c1ad0352028405480a70fde21c2432c0bd10c91fbe42883230fdd21063fa80bd0c2e04c442088ef191a1af44a146178c2e06849c54643a25e1504299887525e635442ec40bd8fea02f44958885066e0ce419384f91122215428085e91152447205ec6430d060c6419b80bd221d190e3fa88851156229c193833910aa2244321881c914f1b2c45348ab832e2072453c68306322714887487d8a02322243bc30329b521d69a889dc8f8303343e0485f89b24e5a425c30109a6521240bc30917c1204e28586b88ff70c0c43a47f5a672033a3f7c5d3044d0d061aa83410676096a321c4d918f90d061aa878d064e0b7444287ef06821af443281ad0352215444583050f02135c3a588d521ce16c45e8822721b20284321881c8fdf0d543c6833f10ca2244a30834c8f1b219438ac1a11109190e181834b0e961c240c084d91109154e0d581a91f1e3dfc0f08fcc850f380c0f08e32850b06ac0d48bc083df0d747ca405b903a016c445885b0332509443b4129838e07240f7405b8a6615143208021001e04bc00f881d035606a449f88c7124e189c0828eff1e0a3c6c0f0867b1e21007e43e8715103a0d0c142864300b60adc14388130ff60ca49f9834300b60adc181800f00421e343f781290c42007a143c2850c8621f438a881d111606441a1805b056e003c010878d0252007c31082870cee48a42a9881710bd0a1643e881d27e60a1443e8715103a1fd444548178a12212a3fac34300b60adc181800f00421e34094801f0c420a1c33b87ef1b22364c193910e803f0d0c02d81af03520a4416e883b0686016c15b801e8f1b0d0c02d8509002e139c21c863d21da457c242428590fa1c5440e83030686016c15b865b0cda22ac00f90dd1289007e27281ad03521fd400f88d711320ca445788d5293e0c6c2d892d8803f0cb42a9801f0fd60c6c142874b2762439c3c688a68feb13943fd88170652154c18d87f4915721f45a248999f461e3241dc6c3049d1c56445883b0a1620741a1800f004206bc0d4805b0d861f4c44c86b710fa4fcc33692cf02520a4418d871509ca52ec42847f5a9761fd21b0c4bb06c122661a1805b05860b741a1805b0d86142c0078021035e06a444c866d05224b3c09448998d86142c425483b907621f61a182c300b520ee40e93f31075154e196855290bf06bc0d480f901fe0a4431e893090770d0c02d82b7103a0c0c43e8b1b11220d243a490e3180e2182419c32927da33422a9c303035e06a427287ef146e154a415d1ad0699208e0f08bb6900f135c86842d195fe0b44896480584c244b2401c4d726351fbe9e183488fd70c0c93893b48e2b0ca443046658a1214620bdc0a702f515de27c885e8a3f0c3ca78402f858200bc19b885510a2216c19a8861035606a40e381b31fc100be01782e506be00bc1acc67b035606a42bb8d0e805f06b40d7802f06320bec05ec4bb1152009a017c1ab035202f43f78851005e0c4c18b8359058a147c33c80cf0cc9147e0d581a9019e147c332c715237d147e00b800f01161fe43f583d51dd619944878461132e147a017c1ad035e00bc17d47f9801e00840b581268fdf1fbc3fc47fd9d0a36640ef8e7e8ff306ac0d493a08fdf06ac0d681af03520d6401482fa817b009c88780bd062e0c4c1ac87eb819e0b1438ac7eb0e2a20aa3f5c7eb035234923f5c8231156064c3fa47e183523ff238ac8c703261fe205ec5410a66175c7cf402f801e005c00e8171017a00ba2e6c1ad035e0c54a2c943105f5110e13087e0819f20cc02d85330a8a252422186410e2a003c010812d019e1fe440388130c4e06ac0d487ef09d2466c3f585cd020a3bfc0ef8f048fdf204c2a08533035606a42ea88050b7e412481181df1c991c5600780170109033e419805b019e110c0078021025a003c00b808507da005c01086e78576051a221c0cf00b61b3c419853b001e005c01084e70ea64d340a491530fde0214a198017003a03440b081591baa368c2108dcc87db05740b081591b61033e02d80cf06ae005c419805b0e2a003c00e80cf062e02f404280d10689033e02d81ad07da12ec0d784b905f60cdc0678715001e007422180bd1066005c1a8808506890fb638a800f003a110c05e80211066049c2a085331292175c02d86cf057614ec0d680170a8a06bc0d492d3269a14740a686670982130c17d915328660cdc3fe8ef307da)) (q (ReplayFast.packedGroup 6 0x740d58715237d071e00e81ab0352042677d8f0303c23c22019c01d0356003c00b81a927421074019408b8cf23fe2019c01d0356003c00b81a91e1a3ff40e393a1006619e4339907120e609cc22685550c1a18b43dc87b7047645cc1aa808b2032054c7a880eb02110d561d783d5238a414a142c2ff290909966fc82652082077c721426583ca078470441f58b8207d210bcbc108290856192884083eb135c8e341af8c6e4f5a0d6c0ad1fce3152072cfd103c23e5205fcda10402394205ec60f1a723fac0f1902080b717048e340218666135c63e401d803a02f4445401f885647a200ec0bd01ca007401080bf00b61b4400f8bbb1059016e05f8021003a0d540728685035a0cfc02d882d28062e9446e882d0a7614cc2a281af042a443c91081f5042e216ca1288e309de0dfc20d925d22ae2e34a65405b835a0cfc1aa8685017e008400e881d280621c402d910f042b06a464281ab0cf631c202dc0bd003e085c10a831b00b650fc1428ba5098a1fe49ee41ad81ca096a05fc0e504b60d5419081710042007407280bd017e1b44342833f221d02fe0078017019e4de40428284804303940108195033620743c691f526f202fa010c01d06aa039405e85410a66008445981ad21b2175446e84130b7e138405089cd11ee1b0c3c641ad81ca2112010c0e5108a03941aa80bd0a8214cc0b890d90baa104c05088dd09c216fc9a380210ed21ea4303402191ba13842df81af268e179c3b688f70faa1a1419f927f17ad0076072801d108a2e8c7e5401d817a03941aa85410a6605c419090d90baa007409881ad0342154c010929e835b23742df8356803b14cc2a085d5001e06b400b801d019e4de430c85bf119e154c1324619a3ea3f5a132c021196e09922ebc33f10250d5e3c68fd686ab0974072c35701ca0d542a285330a82175c29d8b1506ba246c61345d7817a150429982530bae18645c388268c3303941aad10f06ba1862072c33706720cd43fa8355112206ac43080e510a918660d5800f002e33fc45881df12822f7a209c1ad03520c8411340db9d76036c73e43ad88724864a6284828547043c8af429d9f3a19ec7d3428397322f845294255a4aa522a120c6cb063220e2104c4f50d4507ee98a93690d65076e36491fa80b30f1c88c403184823f3c02c8fb3077a00c2083d48328a500c6083800303b600c46f641db83f63e4c1208fcf195a32bc0f28fa503b63e02018c03104823f3c02c889b1f4907ee1208fcf03c607846f68f8118663e92083cfa5006201641208fcf020e3e4c0f1889b1bd9041e1208fcf020e3e040f289dd1bd9041e1208fcf020e403c4cb4107995a32bc009800900d601cc75c8fbd255207ec104810683f74aa40dd81bf04fa14ac296823503ae07ec34d4031806237b46578cad04823f3c7d281e31f2607947c081db000617fc7ef8fd9146e08fc98a800904aa0a7415192a92545076e2b282130e6a06f40058009050609f40ed82350a6a07ec34d81d4806300c47c982411f9e186477b84131f7a15d402c8fb30eaa1d5c8e0924d075a3cc2209c41300631c747c082411f9e3e9402c8fb3236600c47de471d848207847e7453d8a7a1762120c67b1fbd016602c82411f9d016602c8ded11560f4c7e4405980b22bfc7e7871d25563e0238ecaff0e3a3f3a57fcaff113e016257fc1e51f0128de8078fa49157016444f8f8103ca07846f686191f25041e42188aa80b309047e78cad00b237b451b8fbd15fe3e0408381e31f252bfe1208fcf00b207946f64a3784823f3c2ba8ef700b237b41e18fa5195a07947c0804b1aea3f74226929b03c63cc47c9806f114d016602c8f8104823f3c7d281e11f2645847ec85ff1f9234640014a23807e0f249f54413a1e63e4a02cc2411f9e01641db8fbd08263f2202cc0591f7a104c1e48a2280b301647e44a239f4a30cc01f856b038233ac835870309de106431e948880b309047e785750ad63e946758e7b007e3bdc1e9923729ea022475c8f9300c6069402c8f3088430f1477e424184823ae42ae8fc907a2498409c8fd908423ef2455c4211fb11c7638e81df1f251c762c38c5b1f91090638e8f8100963e94846940d195a0904455471d94463e4c38e8fa49447288c03092809447077c6f649dda2c2265e2ff8fd891370ebc7d989971f7a00c47c991611fb215d44ee803b1dee1d543ab91c1249a10847988eb9047a226a4eed27724a6054c0b58f312532112c77b40318aea07847c0803d1866023c92980031fba3cc4224924d25321d8c0ab91431dee00c41448e7b0422401a4cbc3cd1f91203e25f84bd236a203c9ee494989c20f8c258494582e2143421c840f18d1250e2158b66927f0c94a40414d801a00240a64939861e3e8c349476fa24e1dba498c50d0cb61af419f86b69257143449541078002041a461c3b9118524ae0a0943c8ccb139c332492789e224e2487c4e725cd242e0b392b891e7155c8144881860653aa0dac27303690bbe17482ee88071b0c44040978806025a477c5cb1a09235e1e6928a91a7000466348c780022eca460c001199d22e60008cbe9163000466e41cb834a072a457c309280d20fe18e883e915700046b148a780024a82442c00116450bbe17b82ee90eb44bc31b91ab0822116a135c26b0c3d219631b922c90a30c9438085d301761cb41478ca29083) (q (ReplayFast.packedGroup 6 0x15da3ffc13f0ffd203604087ffa25e02de05880b700390bf616682fd111a0c94420946d0c6e46ac47c85b12696206424e8495033e242449d93d7123a13fc40642fd888a0b34446946d05fa222c3ff480d86c60d9c26a88b485fb51b44a38495093a18dca3684f3128210e422d82fd06fe21b217ec88b11be179c26a83f6859b0b3417e885a9013202424d8495126610f449148099032202421e848d1019216e42d87f18fe2126c43c485b90b61fc424a887f087a224a42dc85b128e1fc242ec5c11271216e61b84d70cfe13fc42e886721a20da41b387910f361c9c37782d506d91f86a57879a87ef243486842fd85fa068416683f7081a219a17ec2fd0fc120e602291e68fc30b1443342fd859a216c17e887905fa0fdc26b84ff068619fc1b4836710e649b442e8c4b0f9a20e439343f787ee246416288f887ef0b1447242fda2b610340c4938505ca0bf447c88df113a251447583ef89fa53a217ec4ff09ae19fc0c482fd06d20d9c8d8851305aa490a166c3f707de21cc26b850105991a4e18587e087df21fc1f7849306c6265c436837f1922255a1f7c87f092a06844338997081a1fc2166c5bf06c60da41b383ef0eda1f541668692932f21fc246887891cb23ac24688e492af140426b867f06d20d9c3938791100d0fde1fb84d712ae10340c4922d05fa188434887d70ef2265c433495787ee255c43c49978342201a4abc2c30a02135c33f836906ce217462587cd21c61c9c16a930c90730b5442e86f710cd0fde3f8849d093621e4279850109ae19fc1b4836710720b2416a832d0e4e1f34348862110da219c9eb913907ee21ca41cc4f312ae44e40508c3710ba21b418584d706c64c343ef876921ce031c348883910e5255e28084d712ae1d443bc8867033e144a4abcc3710ba219c0cf836c928f067c4334941911623aa494c04922324cc449f491b9ab224fa48cc43d10cd24562f08230921b1e443b9836506ce13fc21148f7845e23dc49484db122923de26984d512190fde05083f691c71af409843f38f221dcc1f948bb819e3f92450c6d10261169e19284f90b4e15dc02484590726158c49f4889845e221a426c50b25ad0fc636388a0845f08bc162884c845f08bc1f8887f10da125c3f8484d9176219a423c6cf122d20be1f28024845f238c284822f09da146c1f8842e845f22ec433850911c620bc21e891d109a08bc41b8946905f1424471882e906f13ac366851c905f20bc4238836905f1344417851c908f0b5444448378bce141c340836506ce20043ba8422905f22ec41b86cd105e138c46f4837906e211c271891891c7142445d886709d24d7a46ec5092431043e087801d07121172468c035099d233e3648be891770fc45c4888b112522ce1d283a70a5600241c748b1871e243a456c07122c522ae00490c2913700fc0338086845f16fc1174891867e1072117c36306ce08ba35fc3050d7d21862f393da8d7f17ac3e843f1912210ac1f888730d7e223442dc30509c2216a35fc3f11116224c430881f06c60d941b386bf064a4d4420e85b1067e215c06685eb084a1dd43b483ef09b64b7c43c4891a02a224c1f8888b865a2226986877707e5216e1b183670b7e4c823fbc37f0fee188467194cb0b622c0c8da43f38a0e0d941b385e708450fc61f891e910cd0fc621583f1111613ac4338c2b0b6221cc44986810a0e0fcc0b7885a87e7207c283836306ca0d9c89c80a10bce22241f9488b90e60d8c1b28367111a224c27085bf0bce141c1f78889a3e2108a1f8c867085621cc8d385e106721b1c1b1836506ce222427180a907e21d9c3b984230a06093c43f48898d8e228440f4871864a1072430c36306ce22042718bfc8fff1ffc472934b105d216e1b4836709c602a4957485989c221562df88d4908b13a450443f78cfe0d8c1b4836709c21c9c3b385bf07ed20fe274915c907b178486f483789ca138441b48398c424f5a118c0cd0656068427f823123624344165935b0f2120c61fd91f7230917be41284ab0bdd20b63c6881da27e205a40dc4e106d5204e37790ca90030d9c1b487248ff30c4409947f789de48a43ae80f90fae33dc8c547f5864a13e49d347f3860a33f498d47ed880e4a723e1c301068d1e3626a836a8e6b0c94a0f471d8602521238ac2c128da04aa359c7010da1198600e8127025a02bc5a94631a1b210d2316c04728191866190818a84a307c4128461385ce4442307c7510ef2140426b85128aab1b0c0c145538f061f0a2a3d11f261915162a2854712ae04144e0454781fa040451a45459426267407f8b3c8547183490e400f801e0a8a120c00f0481001600780048877003c21d4083801e020a2a0c00f10b114ee00788888a67003c456441d801e184a209c00f182d0d66007883e86af003c41e4355801e18c21a9c00f107108ee0078830838f003c40d41ab801e20020d4c00f0cc1043e007810e819f003c3f94033801e1fb2017c00f0fed00960078546803b003c0124017809635d2007c0330cf600bc0078017035206ac00e8085205d00be16180cf006600741ac802e819f00cc33d80cf117600cc33b823b003a06ac0d4902f038e05a41a982730ce20af47f08f371ff60a544684353803a06ac0d48ff9206a0784833402f806600741a9802e847700cc00e81ab035205ac33d902e819f00cc33d80cf0352) (ReplayFast.packedGroup 6 0x97452641eb954e008439481eb09ea428c4ba89f709b21b7454441eb8e5207aa329c653047507ae2bd8947018616240f547298af6251c010901b225e4eac3948021064a1af49b683531f36196447682588e530084a4183252796210409642058602135405585c30e52306c25783f50ee21bbc39782048e530c043c9879b0e521bbc102c20505a6300a102c0ab0b8608122bdcacd0af6251c0108aa710221e2e40984d909a61e2ca158a4490271fdca4d91b1060627da408c94100411e2e26c84d5147915ee4a380210af6276c5bf834d0e9e1bd4408912e8c2343745cf457b804221444cb857a8b6b2af426a91b105fe2a222bdc9470b6a15ea2ddc4d507ed16d627c85b5105613545ca9429168516d615b948711ee16c42da84d518262e522dad0d1113a204c3cd457b928e2dbc5c0939f09aa144c3c8877321c61a04474935d261a0f8c88994b70af60b5439385bb0b6a18443c54997804221444a386bd18c24eb24abc5cf0b9200924a3c94713b6066c5bf4947834206744dc494589aa20924a0c6bd12772fa45af493989fe03342f592fe92674e6c53145398a72201a40dc197267a44fc40d492986120602010c021159d248e27485150856234248ec8fd23ad23e62d8925c8d73098498e402180420b1447c86b9154e0c1448e8195025124764fb891d21b22b449a78a62923b0c1456893fb1579216e18884e50b7e473c66d46b98806239c553885b13ee534c0ca86b8923706544fb48f991f22b3455381a1110d180e19086028f4b47f43d24919832e27da486d1151895242689194969203028407c8621289123e6162802091ab4ef420d4855819a29da2c4c589015602a45024589960a029c51e4021959e00844ba432f89c20cac42a407b91aa300a010c021065e162403d83050fee066c1a588d58e92438c46a48f7865a0ca45b248eb8d0e462246ad3ff15a101ee0cd86c310ba100c0a58f33235201ec98c4589865e00842c487f703361ae23fbc32d15a11e2e32787898f161e2235cc3050d720d2a2c4c50b0b1104a686e8ad0812b025409446e5812a1b920e5c09503951e7e04a879e8f1302543c4479d812a1e7236bc0950dad1ae63a590e719b62af22c4c19b0d862af418284e10b7e1f4446a85e1064e1ae2165c0cd0bd60b2a197c975065e2a9c01088eb13ee162447b818f0fee2b141609425151123de367877714c6094c046888c8b1323ac01086cf0b1203541b885fb267e29da2c4d1a7119a21742c48beb0a5a035453b8ab300f603342ce808d0b2e36aa475c9f7031e500c55e48e581fa03fc5a442cb8b7e1f4430382cb059243c242ec4e908564c3a3fbc42b0fed0cbe553802110ba436496180a107e22b4453185c10bce21ac30382d3065e1ea246fc15b1e65217601092c301420fc45688abd0ecf16fc27093470ece1db487187d512024c32374c5eb019a1ba2353c4e518bd17b60ce84d710b915ee2f686a70af6108a118c5eb046122d689f8806913b0fdc5b24777831e3302159c2b30eee4ab2449c793100d223603c8e2083eb0c3c0fa488b814250fa444c30b29e100865668021159e4784553888789fe21e626b88738fc2144a42dc32915310086566887f00422b3c42d888713ee21cc1298878910f330453188678d8a4b7242dcacf09ae21fca4d885b062a219c129851313ee448c3c9487f833a25d2010c02114ee0ce436282bb135e4c9c54c4879862e4bda439c6c510e500865678a7700422b42439c4d710b6298c27d830f0b82332c436c5e1238d219e403879321ce219c18582c11511219e66d90d91579216ea748a6290af0cb41664005a036001489748358662304a20ec323083902b66df85c3015a315416991f927f9207e19690db18d9206619694ba90131b3c96e480197d2191438047f18f22438c41a94f08f870cac8d8460f862252121fbc5e728fd0fce1d083dc86d3035475d43678d9a4b721b2c60f289902561f98095111213640b7836906ce224c1b2887f09fa0fdc3a487270cfe1f0c44643f78fe220021b2c3f31126143432d83f311260d9404a888909b20fdc2f085eb232a215a3f8c0950fe2219c181836505ae0d22400c365012a222426c816f09fe20023f8c2c50fe2223404a888909b205bc33f84ff06ca20023f8d46d07e6202444447c386ca1af465a45118c7a4f5a1f9c889012a13641b2836906ce4ea4a6b4365812a065c44443638cbe1954012422f8b9e1a8a04ac22f012a221a17ec47320f50b36a3087c2812b207c17e87f105fa265c16682fd111a0fcc28888f7012a0d8c1b2901b225e043405b839f1f5210247db409586c60d9440c901b225e3ea408680b7012a216a1f9c2cd05fa21b444685010d020fcc40c836310e6324440048738e7a126443c485b845e0d8c03384331c4a3eac06f8ed4812b4eac897901b012a001400e806d10e50fce16682fd10da22341b1889d203644bc445810d10b60e7c05b85a707e6068484286cb10cd0fce28083f30a252276117901b225e0434445885b073e02dc218485ba03604341b1836510b619c424387ff02ca169c7118fa901be3b4a445d01b021a4eac8978095000a00741cf8873a692216a400c801292d21b644982cd05fa223443689970a671af437c93510b160c9435e86f906a61694299486d8d7a216e9a8836306ca44bc6ac907c90330c944948c011236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4842a24145946a0f62090c499093a25ca089c68503e21732043c5bf28b9020e0418321010e13cc09089350226046444e80af0319044e49a865b0a1a10e4240807109e6048c090832101e6044c33040f386420d3a043c0830cb60c84287808701e604fc0a240f38106196c043848701e6019c0b290f3159a20d428786310c323e6c1088f891bca077c04c41658106196c190850f24f203cc0a2c13d03d6061409e81eb0a1a04540b2889d0f62436442a80d5232a10c412286ac81e7196c2868acd090a110456840878106196c2868321106a143c86c80f3085a1ac40a28185069e3bbc05a9025096a3eac24086fb00e2021c6f24145a1b214342328df51f5605140389287262e457a0a2cde5006207f42408fb7096a265c79d861904de1d8c3898f9b11e60512358c65b006243642868acd090a121c79386190882265c879902503d60adc7c48fab00ce0a546f2815b077e26b2079d0d90106196c2868685064205c441a8813160a2c0c0c2834f016a12d4240807103d603cc58388391ab24a9c33e8f9b24421ac47e18fc1162317fc7e24b079f9619ec97083e09607143432d881321b203b4581918500920adc1c9915f0b360e7c03183de9607143432d881301da1a140b88b0700e2051c0f5833d056e2c0c09683cf00162e2a583c52707b52c1686c917a90271214409899696070f8401d87b1248204b257fc13f027a2bfa0a2c2110131050e0a2814300392bfe0f5912e941313e432f8a090a75276e4ed925295ef09b429b92329027121c566839f10261862568c1eb0c312b3625a925e8b9717442e58024927f24fc00e48d5a61223521b6c32d06d929de1f380ce947b50349de83dc8adb0a3433e43638ada0d8a51bd18500760f7251ac5990b360092504c6550cd22702502c43f0909277638b84ce927f1ec487f41c5838a506a2e7c93f0b9e17241b1861f0049276e05a803b0aed27064ab893e8c3f10fc30f49b985fe33ca44ec13f113907ae05781ea933b019c0b6426984d217e24cbc321096a110430c834f016a04b2379cb7316da312c5984083a1b220d404186f31586135441546f38106436441a86f3186e437417f895f8b762a12379c8350a024364476887286d7126c5644083a1b20c8441a938f155a2a8c26a836b0f261da404184f3186e186454080a111122aac37991aa8107020c4a3c96d1237126c55240838c06436441a850f01062b0c4af901b225e246c979810d015e251a4afcaad15ae216419482bd153d020e86c8321031223b441a83f70105251e7cd8933086923b626984d51575020e16186030642062486c8835154a2a0447680829283189c55d48ed89ae2a94625913d06d520d6287883510ff51cc87a485f887213bc5f74835a1b221fc0ce897110be39c41298337087a0aec427897b12d625e42df883490ff0b140d0832103122a9430190d911da020e555901b225e169c08680af003a250493c8083073e21fa4a0c499154124ce00e867124f1246e6308677276d23de033848691db06841618a8121b22a8c42f830b11da2ab486f85e10fa123b6190818903422a941618a810616436455185bf09a643aa474c2bd1521227609e801c90bf067442f90d9087a22744b3897b056625c244ec2c510bd21fe33983dc90bf39c416181a11ce2217c556860310fe2aac80d912f021a02bc00e813f0a67196c299848690ff06845408e7121b22a8c1908189154a29bc62587cd0ee624e242fd0d903422a8c1598a6e90ab02bc04f84b70c31204e057835890231fdc010850f17d210c43fb80c725ba215406a8eb08f171e2c16280c68fef008436580c68a7b03bc91a893f0a5e14f23c5c021018e22fca36945309f252e489c878b2906102c36587f70a4204c23fbc87f11911e2e063802106321b2c15d84f9227252e445f8281203651b43b88c2925ba086433c947c83ab07548174771802a002409647278076543222ac4f908a91b7e4ef849b173918462f389de818f031c308891b154d0fce2cc83f28cb31c2426f4447a6da1482094c42b06fe0f6a063c021018e2a9c30886592672111c0944659818e30c40104611954e008406386c9064a184444893510b6243f456846118042031c364885501aa096c76845b586464b7a2c4c239035515ee0d594b4859f030c2c48e7c818f031c56641eb816a0072063c0c703422a9a063c2cf03d60084063878b0dbd111e18182ff142d031e16781eb004228b49cf84d910be144c57b879306461c240638b6f0ba61c048d5863916ee501459a40c783d628b4063802083d700840f582cf088e2a9c2bd861715a2298c4258ac48af7111c5538a63040a2af2223c02110a20b3c0f58aa70fee526c16185b4859f15ec408893313ed031e26c90d10f221e4c384876909fe13640b780a917c2205c0be93a3018e0f8c1678b350b621c9c759844716ed115639784548af700842bd861108ab0cfc19281710d064f2c35e865918524d4431786350ca208ec405845501de09b4a4185768cb30c9435e8c29282a0d4c31786588c231844553457b804215ec27c872f8d7a08e429d93d50cb308ec32c94b48c2308c453b457b80421af45f4885501aa257a0f5c1eb16fe15ec4a381b7169e2c44183861103d604c435e80208dbf1b7c18090dd2736293a36fca050dbe2c4a0f5c9470af62a9c0f5807b8fee01ec5314729a356) (ReplayFast.packedGroup 6 0x7947fe4415882a0262216c72d017619d220ad02d03c241721e7c68512210d8e259921e853b143498b41dda3d607aa0a3c03f00761172069c5ef15ad01a690988fd028d003e007806925ba034a0ecc0cd14f9034e034800f062a034c15d843d106a143c16081dd0a8a17ec218843311de0d7c17381d90ce619e430f8a3483b317ec7ce91bf007a07042b2852f085a3f5a0a3d42d028d034e03488350a1e24ec069800f087a17ec03488350a1e0d8c1e785450866166414e40d381a64b44007843d0bf601a441a850f06c623bc1e785950a8a10cc1eb83cb146a1664a2d8655096612fc27d84870a2607643ca87ab0c1616c448182110829151641a80691f950f3e21e85fb05760774072914904263e0a1b1c83500d206321aac03f29310a769eb88ef06a908e685f848080d3003c21e8315047207c41608253066e1634138829d0f6a475c893806d00d207042438d1d04410a7612981f1062a4c2c3004239801e0b14007829d05764b840ee90e10472083c0339348853b003c2a288350576077414e4239906a003c21e85fb0472143c1e784870cd219bc32f86551d5a10c41e988ef0b960d8a1e7c3cf079a3ab235dc52b2281132626485cc8bf314bc29b859c8b1b0fe443d858d057619c43e5927a847320d428782390a8b0d74007443582e61bf211cc4331f35034e00785450d9651b45f48c2909f2169c9a88a090c5e14ec2e480d3146a0e741ee89db090d034e00785450d961aec15d82c5185218bc9a8823917d222fc0b880d303e20cdc3df8a3f0bf1034e046850f086a077406993090e851aee2a29337001d1ab626b84d5139d12664c9849913211a8e24d8a748a8b1514160800e8d2712d456692f5090119d610f8c49044b08942b2821e8a8b436400788350a1e151412993ac8b9b131ca1c82fa8a8b003c21e88350a1e10c406a8eb1019a151204fc01d03d6027a2a2ca7d14f629ac3498a7284f307cc42a40d3816a034c744418586160c2451840b984c203f413c408387860ef4712400f801e0614041400f801e02e229fc1251d75020e41a818d0172020c0c2800f8586003a092c0cd14dd020e05c82c30a1e02e40418125001f003c4a34083801e020c41a86bd13de2aaca018aa2885b3f6c4778a350bfe3f42197c4390c7a24d40b2928524c50ba618294f0824b0494368418d8a1e2d7a0b2c439090201c490c400f8a1e020c33a80b9106a0614092816525e2003c15b818d06061aec39892e2831b4bc42e6400f8a1e02e40c281250c6618f421c88350a1a24d432d90df090208ec038800f070a0adc161915f08c1061605c863d0872143c42f92630fde0ba421686d10a1a24d424080712509059633a80b9010620d4287832f024a1514978853f03190496319878f1d660594278892712ae0614092865f073a10c4243925307bd063615b818c865f143c041867501720c6c41a8841065e03542188eb1019a29ec42d8a72865f27a44fd832f13e50ba605c863d106a143c9eb9434831b4bc40c68501290a144c18282e8831b290c0c68a528ceb1ab441a8675060602e435186fb056e1d8e1a58731865a0ca454f46fb8c6607c441a84d90636437c11d81b90df6174411380a10e275364a3246fb89b20c0c15b84ff21a21e4c38488810e622a5235dd48515851ab641a8675060602e43568921069629d41948a6d056a1ace24d89668d63209456146ad8cea20d4351c4d9235919d605c8083106a19d43f792d1105519d604193c50172173641a89f30a1e10c47e583f713fa1af415b818d13f50ba63c890e314a620a4506418d860a21643e883290656178451290df141502e605c8083106a063417485cd13de136486887930e12205ca5880f927be2a8a2e6c18d010620d44f784d921a21e4c384812085d32a040c6c0b9010620d40c682e909b243443c9879b0e121bbc44090cf280a31944dc80f90b9a4f7c4b88619857a2a522e6c973057a2a5a1ffd3d7171a4f7a174c2e906460ffc26a84d313ea46ac2e989f287ff13fc289879b0dde26e44f683ff07ee27f21ffc50d0d7a1f4a174c82b09ae27ea0c6c0b9010620d44f584d921a21e4c38490e71102433c542818d151a2fa435e83f7151d063626c80f927be2a1c226931a82432a94540940513dd02e605c812102cb10e427883230c6e249c8d58701258d048605c850f106a003e21c803508663f2c64d86d10a1a196c49a8481217e01c47e0928722c6437c98b8fc50d7614ac29a80d505d217fc7e18f9b0baa086427790ff07fe003c8c540b98172020c41a850f08663f2c35e8121271e059426c84d3145505962898aa50f26126438485cc824304841fb814189b2134c4fa41219596126455c40b98282143c041883508663f2c368865b0a1a04840c691950be618c433a84b5098a10fc220813f0b9610648eb80b902c9063641a818c8243143c219812b02423bba0a0c50f010620d42198fcb0da2196c2868035031a0cfc8ca86190c62050433ac487250e393c4ce4141828204fca1c8675123a489406886ad001648da33acf9b193648840b48e748c631214240813f250d1866968882b295506362878433031917365b48a27280a2cba2a2c9fd1586365c53e4465a15a17fc859442d8cb619a43594245807e01240b6422f864618d4117418d84b63e6a0c2c3230b3219d44ab86a282cb24fc059801c8243)) (q (ReplayFast.packedGroup 6 0x4b4a14cc8f312ce25ac14c896891e725744d1891f13a51da64bb80e511e61da246cc4eb11b12516281938291e725b44b891dd0ec2028419084ed269a25ec196876710d625e42d893748cbf197c9aa4769928a25c447989810d161da2479c68b09c2021c3ea876d11e625924a2c97112ee25144b6937f12c9197e9f8865e928b25ec6188978923f0414785429984c20a62479cd0912f122961f8897a9123139c22f4843862222920fbc2e103ee3b3223bc8f30749084e9389404820f436c9a040e592ee03940838212841b252c9e38966820f041c1b386cd260e210a083d46d267215a46158561037a041c09580c3041a26144ac899f139204144a2420d820e030c99c946d041a02ac095894d12fa398c4c3420d820e02ac61585b11296138c106421381ca084c36484771862210a23bc96d12e211dc308c0ad12c911de4a586c929824d4431a86510bb2169423b45c58d92171223bd4c10c6a18bc177832511224e24364933909d61a0c80d93ab25a6514c8f78771086a454c19d866700623f6c79984771f7d084e07286c9042511de23b861091ff41fc1df8e3c91e721a42b8421381ca4bcc109426983e20cec13442138426210c072832325be4ce409584eb27aa45142e4869f0ac207c497c8521146a23fc10c812b11e60f4c1c9827101b523fe9b788f39df23ed463a8fd0908717ec4798fda8e1b244c47f46c792aa26dc082899a8ae3162c879824a842730c4072420d8e1a3152072c977141a25e407285db041a1b3c65c8984841b283407285db12f21b3c66940ab815602a44a640e592e225e42df84e11012039496183f10142259c4e6897a81cb25e440485bf01ca290410685e90d9e3f5c2b88fda841b500c4a740e58d8e3f5c65b8cb3062a469c48f85a5042608342ea88431f0615640724a41a806258a386cfff0e1928364bc897712e22834201896d060a336c3ec86ef19e625aa089c1710642044a51fc6c3270d28ee32d8554946307ac3b04a0d92f625e44b68bf512e1280652085c11401282e09a8a9493b702844d6c5c10bee47f4101499da9064fbc0a44999933228540808a3a933303f407f8b4091cb04d4548485388621af47e547b1833e2a9a3a1c8e5142e0404522443b8f221e4c8718773087512a621a812c88eb125440842cf859e067c24a878a859f1254167443b89aa070a167c19f033a1fdc40882ce8693125455341c38d020f8c2f39113261a108c23a82d50e49067e074897101d2070c3a1819f001e2664286893121be196c3d885e1087612a41948cf30ea21de486884ab1d560d2421c933489532bac2f68b6086931ec41a487490ea21dcc3bc90d10952108a21dc1c313321d0c42980e908752666007874301d2067c4cc8ac2887724c40cf82b708762b0455d82d1150910ee32d90df0a1a10e42798935038e12040b2845b250e0e1414f843a9333460452f499786522a52429c0e913e603a4007939b14bd1d0e3a180e915451d0e3a180e912911d0e074874312e118ae365862a8e871d0c21e80e915851d0e00780e90a02297ca748ac128da1d0a3cac985273225623b4c74713791d7e9ae8ae881d303a43af896d001e39c410289648ebf10f4074897b0a02003c4b2939912961d7c08389788ebf03a4007874712c9187e0d98ff48b8b0c9427c912f2756406c96f861e81d303a42e2843d1ce11716074800f0386143c49884310bb6223c7e140e9833a03a2083d46d0582041a074c00f01d229a405585c5040a2b5c3af8aac81d3003c26a85010a261e4c3b480e9132e1404289879b0dde0d3452d40e989aa140428987950dea003c03c80e9127652dc2d88853111d265e05585c3268d26462df89fa92af0c1418189fa8fe30c044f3475fa8da240a0e1c1c3087a1d7a0fac5eb03e91d7e3af87f1129306744b8475f8ebe1fc40ce89668ebf25244bd85011292003c3af8964929306743f84947832e25424a2c0a7036639924a1d13f01891fc64a187f1038610f456149438fe229cc0e1882510bf23b4a3690608fe3217c26a81c312861fc405585c50b8610f4a5b8b2c8b8b13542e247f19286003c42f81c315b210f456d85010fe21e324a1c85f0386251421e894326ce2b5a4a1c43d001e29a249fc74714d124ee0559304923b259c24e8a70922325ec24e8ab88b5b16b41f4488f8b7e170c53344998932127424d8b1e90bf217c0e1888f28da244426a88250d452446a36888f1207126c56545ad8b5a0bea479c5e70bd62662447c88f0f2222f627f8c1a9137179c53e488fa1c6259c956897a90bf10f40e147b186020c14584442d864210b204fc7b1013d21560ca92e2905b065c41648498cfe2522114c50904511fee0c887fa83bb0c840ee40b9861202e22c4c6bd0b111ffe09e87fe8e2b0b1438a483986fe250a14dc33105350db60cf836c830b0bfc0c24811801e204230ac3c91135069e03087a2812b069c04a45678ace185241ac3111179204e0d091b0853704d414d47d389ce2122294c30d0a511efe0ca888e8f1f0cac1968a7c8e87126c55d41c3801e070a37ec6bd0df1171628f87970b8a12bc96446fb8656300a33ac30319e519a607f8b328cbf0c048e1461f8c56520c09645cd8b7e2c5a2bbd2f10a25070e738850f086209647cd40438386011c0218576820f041c897458d8ce212121e7c5cd079d15160b48bbe89f7) (q (ReplayFast.packedGroup 6 0x29a2062c2cf12f101ee03d80c50e1a13f4167897112f2147c4b2414187ca28d2062c07b0d3a031461b814110c625d20a0c0c500f630dc1b540c580f61a740a084ff02fe01ec0624141869205040f6832f10c6253a0a0c34900f62474160814113de20644f34141869201ec48e82c102821f5c2fb860f14b5050638787790db614440a0434980f624744fd8a67069207b41978942869301ec1608aab123a0fda0bfd4e9092a298a062c495159d01ee160807b018a4f2c167897112da25944bd84d50e390316160807b059e25c44b68611129501ee8bb85f300f625b44b2918112f501ee2f9917700f630dc48d80c514d2261453040c5a302240a03dc5f322ee03141a4849500f5031627f82b70be645dc06281410b8a144c24e84d913e105060a090d0818b1e6c37780c514b2296c33a89e6818b1e6c37787930e121f0c4f780c509b205fa3e1c73118051e964b889790f2e2592386c19f10ed1bc62c884868d6343342fa469d941a2592326c1df1f0918e638689131186228a319cf6508e24262294c3130cf913ee25a9324885b07c4216431fa0d213ec7104123932a26fa074c0e9024606740d691a2862714bc295866682470b04091419989ae13644b0412381d2171c091849512da06b427e894b123a0c0c3e141238b8e03a409181ad12da06644a541ad986e06b2091c1230fde0b3a091c0e90b8e048c24a896d12ca1bc44bc412381d2171c091831309fa12544a5897b0c9a25b2189c0e9186e12540d6c48d12e5048e18f85c7279645dc31c86bd059e1a742d8897112da25940d6894a818b2a9406289ee81d303a431985c706261e2c01087f713ee24644088a6311e214a49e08abc81d318cc09183eb057e03a2091c6330b8e048c358800f087a1e9452f873315851e9693685f3001e1e920cbc19713f51e960cb87a4908f170453047a593b2279a3bbc1f514d11ac621e877710be1ac23bbd26d001e10f44e98a40824718cc09185c68a2303e442341ed833e25ec488849b0a222b2a091c19f0be610f4287800f0246148c4e687a5227602840f64123948a2a7c00781230eee1404a748a408eef25ec4fe877714d1048e00781230d461ccc4ba4a9f904a2b5a522c7c1024624720c9c979032627ea520c5ef14d1283643189789287218c8688943159127660fa89fa93a713fc9cc85ef13f91e960ce896483db07b43d285f6939b06744bc497592ca253e24d8a60923b135c26c89fa8c6718cc0634877859e25d2319c5c7046218ca3e0c4d709a62b22351cacb093625ea319c6330b8d0cbe286865b065d18ce0078a5b0c6639c49c6937724da3b1a319c6330f8227ba319c123154a134c4128aad2796177e4318aaa8b8f29ac0a2c2c3028a29aa0bfc30d02fe211a0a2c2c1028912662468a74828b259c0a2849920da11d44e64499859e18e48bb82cf14de27a4351878f10ee03e4662891c828b0b3c4e984f7063a143c73890d9186e177c0c5825906b23e9c36894870b8e102c2088499129e18cc1cf814493a70b3c8bb90d9139b29bc53d85ed14a926de0c989e88c3b18741364947833a251a4d1c325235523e65f693f7014223e24adc48d12b5265660389aa9327125424689d8930b134c1fb494f929e125424d8b26929f264c2468994923f1364a6c41998606066448f41f383e643fa48fc4d911e923fe26b84d9143523d627f87c28df7201c529452983da14a2378c5f70de21bea479c32911b313641818812909b195c745481f8602207a423c63d27a5210626990d08b53143486f865b038e16a20ffc261060e1d2c0ff873904ed043e277810e83ff19fc3a4874b05b6439c0ff441ba40a106a417c1e31d79080e10191f903011f6e2d8922a8ed3105c8c38387105d1cbe3978dfb203a078c7f443b39c6e39141d98e2a82a3003400481508e5f1cbc0f081e51c151cbe82181df1c8d020e04188fe8d9b37a40af8ef08d6f3b8c0ad8db28d6b38f41db8e308d3301241c7414980e2052234ad04b229e190232fc52b07491936181881e829b053490145718ae2458a31fc439116d17ce27a862a8b8b18fc9eb41f983f21f6a20dcc1f23c6106a0d5c6bd282a210431b8b2b05be0b748cc85c70356009435a85810cf916a69eb863086a70cfc35e94150af60d4c16f85a9047623d401245a98d7a18bc8cc457b8a6a17cc2bd45a58602197a021c32509f24d5c0214589865a3f52109c303042515862f4906e85331c4426f4281867a5102072c33f0d7a1cbc259937b0d6e17c42c440ab81ca25dc3b48971050202ac48f897910b6252a140c0ab041b142442340c3819a259a055c97101860a04106829912f216fc36780aa85330a040618299041b21344bd40c38502030c367856112f216fc055c0ab25ba08322b0c28101860a6696180a10ece25e2061c281114a25cc4bc82c10b7e252c26d89690152189c34a912509bd02ae2ed80c301563a6a140c97128da1b342b49307050225ec31c82bb0256158496e88d901aa17ec2f38299098630ac2e482bb0ad218e4341821906a21a6495292e10f5d158618c82bb02960a042b48639025618bc983897b1856158432885d9018602ac33385a90b4a236426185c504ae179c7368e9d08e623ca2e2c3370c9a4a9400a86d9232d0a0661586cd0ad24b0c96d93ab0c72171415d82810ee2318496e8679010a075248fc4eb0d9a) (ReplayFast.packedGroup 6 0x29416280e912f24364165894881d30044052800f004213f416280e90326135c4b48513091a2224185879312e625c409990e70d8a02ec2d886910c42143c06a80c3287e1dac1fd8ed8814b0b144b382c501d2064c0cc8011062a0ce48d1881109fa25a44a587f90a2616cc2dc87930e12439c36292f717da1b6c3ae82bb014a028c07d8623135e25ac0e581ee83270b144bc40118d8a0ce434e8011062e095c1af4011800a00440c981f50d8d1a76002869c86d3030c1b447d7863209bc0fe81b328ea3ba23cbc4fd0a02277a3c4c4731b8a3cf40f18f348ed7532ca1f4751819a29d213ac31904ae4bda0d8c30904de06c49de94cf04e91c7690292c5030d09d613a94b08df3098489946c7936e259a334c6c70cd21ade07e810114551ab607489688d27306c542464ba9e229ca31ad4f11575187618491ae8c33196c31886f88c2f0bfc8e145f385fe23d44f445df8b7e4caa09ec6850a1a10e449a813d027e23c408745a987da1ada2bdc4dd26590b6617f82d884d3066c1a6417382e609a2197c6ad015507ce0a9832e81d309bc07440f581ea1872059c0b303e505161378144859f054c1674405880a20c22a3ca37025914f625986928a3f179c2a343f58bd6283a1f7c5130f261c2487388f910850d069cc89e88493449c12443018e7a2adc4928ab8829f053c541426d8a024e620e6c26d10150016162800482ff07344fb414f93e22adc558873d284900160a78a5b029e00140bf874715550b8627e8aa682ff05fc3078005029e2a0489780a1203603e42e182bd0e562a42002c14f000a2a8a0a7c4ff029e001452f81a10c1e295c17f84d502fe144c3cd86ef124229541428a6905c253c45334277a4aa40ba0a7c14f040b0684102414f868200140bf860f04ee418456087ef029e48b4180862112561fcc54a434182fe09dc00287ef06820c0443288ec868324c437e891514e50c0638e8ac285030cac53d4277818e0684102830102fe09dc1408215000a0fbc5604301800a1fba170c4f90d7a0c9434f86350c5e1a140b882bd067e15ec405853d20350a0600288ed04ee05fc30781a106020a0454482e1159e053e7d1814e85030a0427e851f291d0c06a568abc85c32af427c832520361af4897869f01f24d44050862107c616c41fa876b0e760d0415e8a9885b30ca41a3428182fe406c89780a10d7a4d442d884f9064a1a7c31080f90c1e123416c8a8684ef001406381a104ee0cb460187490ea2438c3bc8c070f1a186213bc1a1040a2b0a0e3c5c11731053e3cb880312822a12002c14f000a296a0d5c7890c9500160a780050bbe06ac0a783530d7a096406a81251da106ae0a78a5b029e00140bf938f29d22aac5568617154a134c289879121c64c3419888e8829f09dc0a781ab038e00145338807038e09dc0a781ab14ce05fc08c879321ce200c310922d198a298c2498a5c829f05fc0e382770c2e183c0a78a6914ce140419684d7102509de0e3800502fe09dc140879b0dde1e4c873860f14ae298417f8c4b1242299c22a8a54850321045304277838e183c52b8a6114d20bfc26985f2838f05fc002830105c21f5c0e388631592437421c823115ae16a453d41c782fe001417084ff018e53a430783010fae16f456490dd023208c456b8a7b06020d340d9874b0e72124c55b8cc527ba18840e384bd04ee0a0454e47d78c2e43741188acb06a629d22dec86315190b8600284d31055001600281a114b5037e204845c800b06840028aab09ae016c2f0817f0dd2179c53787d7067e0b844a18aa4800b05fc0d0860f00862a04287912f2036043405b832507d609740d980990866352c20483af101a08247fa8fed1be216f406f802b1d7e0de4002806d00d61d5c7f7902f1fc24704335857f13862412170c189270a0b8412e87b49287123486f80c692372a3c48cc6f71595226e48693fe90ef17ac44d47778eee29f2414cb7b10c62bd2389c35310a51bc654788290b8d073624689f482ff4e340bf86f109fe27bc26c85130f261c249c881cd102e2bca378c17f271a246c9c684d90b8a1c4a0e6c60f10ed05fe0bf81cd13de05fe0bf938d0de213649cd894e8de34e344f384ff04621bc41a989e882ff05fc4f781cda736296a0bfd38d12861364307891909fe144c3c9879b0e121bbc0bf81cd129d250e9c689fd2302279a478c17511e1246e4ba860f1236250a4a7c94f21a126165418493151125d626c84d513e5253e3cd86ef0c1e295c4dc82bd14b1250e52b8a85015a27aa48dd0d10f361bbc4dc82bd13d9246652b9181151d244e097817323ed23ce509939d15bd23c627784cf07ce043a40ec81d0a25073618381cc91b33d8c2389096918716c488e458985fe1622451d39b161d21de9cd8adc90bf28cc6038a1e903f11bc8894819833a25ca307c60f05820b0c738475f8ebe2bf23f7c1a115451f5e0d08aac8f871234565405b861e016a387d39913f91c364f7881f13f91bc6a7489fa8dbf2a7456b8c07159d19d61948a9c8b9b17345854611a9d22922307c2c300f517de280832d11b117ce280832d1025171649d90f714bd144692a92330b0e0f7a1b5d2550de248ca1a4d233049506b65ba8c0716ad01ee15b807a810f25c4043897880f70cbc03d82c1102206b427e896d12d623cc4a5432f892a204403d41ed93261b7a0bfc9fd2722)))) (q (q (ReplayFast.packedGroup 6 0x4455194a3081b45a43c642b98596103415c843a881b1354476840d154510ee1a084fd0022144c3c890e3058a528a15cc34109fa0ae4551843b11791266002801109324364561449980220d0426a84fd0a260b143f08aac881f00444bd434190220012174ccc508650b86280832d01c90b5e0d78a2685ab0044287880084eb22d463242318022228c525421590224e6c58b4209a736263a0fac199002202944b189d10f2e20720ccc01109b21354521418d802228cca0484d9272a24a20a2c6cb031904ce24d89f48227126c54340d3822620440cc85010266034c52a94e914f5034e008882509ae034a099c1990a02044c408814503ea13bc099820906822952104c5010022209443e84d90b62279ca5c870c8333044c408801114d20664099877715ad066600884ff0e1d04ce089881103ea06640a241138412044c2f7849512cd044e10484fd03ea051428781130266247441285130b8e29ec4f487930ff21c2487385b1296224a4480875c84130044104860f151d08260088209092a25ea104c01109fa07d40a2850f022627f426c85130f261c2487394b1125203e4050820915ae1d749fb86210b625122104c145026607d60fa8811000a08242f786b314e908260fa8811000a004435141f583ea17bc24c41f580221f0a0a2c14500220294a4d82cf03ea2b0c53e897b09aa306c3cd86ef04122a7ca01878113fa1034556420980220d34a368aac83eb07d4412820920c107d616785c712ce29cc26a882d03ea27a42068a6e8413209443e89750b62268a0e5c81713f9051600880a5293623b428987910f36438c3b986ef0396051441289391585072e00886f111da07d416781cb18da259c102c2c514dd07d6008878f01c9072e167801114fa25ec1628aad05fe24820ccd46d064a00442878259119229343228208826750ac00241138ef60012072c2ff1025021e19081eb22190046072860f010e00440d08a8081cb183c04380e50226066404380e50266204427e81cb13d62a343fc85b10226021c07288ff09fa144c3c990e7151a200c310870913d6433c07c8bed0142143c2469449150d072e40884fd010e039407a8112826703940898087026606660cc8a570bda2a32099c0e50226021c40884fd21b203d654282e91519039607a8353022603d404380e5059e00144be8205133d044e0438011150103d604380f50462171a07ac087002203d40f98a8081eb021c00886ad018b0b0c5404087818a054c04380110a1e468406280f5123e319207ac0f5110e0314167811306a6021c4fd411381ea021c08989fb09ae17ca089c0c500220b3c35e81f481eb004404389ee818b021c008850f21ea0312067c0cd13d10316067868b018a204434e40c5819e031427e8878819f021c06280cf12f2001407a84fd102103d648e8872819f004435e818d11b60d4c6a140c580220314408800512d90316062848d0616135c27e80870022143c06789ef154a201c27781330f2616c438488431252131444540cf89fa09d2062c011018a2aac2878712818b004455580110d7a350c2da948c810f033c0088087000a39c44438011019e072c10a8087018a00140b8868512f2125424e80c7156e143432d8ddd27be059453b40c5800a39c416780c503261eb44b840878396085406782ff04de0044007832121b2031c16784fd05aa0b5c26b85130f261e6c87386ef0d22188404389210c96481c08982bd01e90b5e00881cb001e031c27e90d9059e085406782ff20c225e440982bd0ce90b560c48e70839700440e5800f000a39c405280cf05c2103a0e5c011018e072c16a82cb1ce10b5600880c70396033c17082d7091a0b5434e85ed14c10b5e00880c703960b8416b440f8f8220aa170c0110d7a11540fa42d785ae00144eb42d78022031c16ad0d90397033c0d084fd019e0bfc16b81cb091a18d20e5c4fd1d56144c3c882ff15822b2440983e305aa072a16bc50f10a5033e00880cf05ae003c0028e7085af004406380cf1ce200140f7d15b2919033e0b8868503de0b5c286865b014a10e46ee816507ce033c45d840f22ad0b5e00882e103de085416b836921b214fe55594e914b50b5e00882e103de0854002877b05ad0da616789b5111226f216bcaab04eb222455141ef802207bc13a800f282e20a4868879321ce312c5554275802207bc13a80c721b2123441442cba1b2001213ac01104de505c05282e10a261e4c87386f311122aaa0fac8db1a8507be008845501aa1af429f41cb85ae2512052c19f001e0012008c01110ce001430780a50022143c0e58455128e1c4a0e5c199033a183c2de8a56833300143078968814b029400881990d824b74002845523450666052819d014a09bc008850f0d8a4b7400291a312f20c5c6b48193135a06cc0508099227610c20c9c00512c903a6002939b1319029607482cf03260294074c19901d2115400841998022219c0cc8005065e067c01084fd0a261e4c87387a4833303a486c869c81d3143c07486c116be064e1a9801081d3004443380e912f2252c660896481d3004443380048023004407482cf0d822fa413a40e980221b0428780e9058a064a074c0110d820c6441086a1000a03a406a80c30e8a3b620c9c43101aa030c76c40e980221b042878be9000a148c1b440118022029621e84950041004616289670022) (ReplayFast.packedGroup 6 0x17dc09389b2828b13bc26c8144823b119c26c850101a6143c2fb8127023903a626c818d10220664074418d892a136428085f7137a144c3c890e3180e0aec4d8411381ea039c28080e500f60ae4185811310220084021818d0936072c0f6849d29d227fa0f6c4d727ae188439141cb8086072a0c6c04329d22532089c49509ae140402182e10a2625543c882bb21c6301c4a940f581ce039403d80f5105a044c167832f0a02010c06987950a2617dc3c9855106d1044e167882d139d03d6167850100862584444895881cf039403d8043002203d40738113284a0634408802104620ffc9cd8b00831b136400884fd092a124c4c989c709de0512089c01113ca125410a40e781ea010c0088b9b12c6294c24a849d09ae0c2c0108a3927ae18849f186fa81cb0b1403d80e701ca044c0c685390682124c0f9819f154106362fb8aaa8227039407384d9068213f4002807b01a6044c093807b01ce03941a084fd00860634196861d0aed063641684d9068213f400885130f22438c15e81ac822720b456040e581ce13641a084fd000a034c0898127022603940738341092613f4008818d033e21e45b5419f89de13641a084fd028906360898341091a13f4008887916f905161bf83ee822701ec0a240e581ce0c2426c834109fa001403d804301a6044c072818d024f094c18a89088227010c00893950505039e03d80e7058a0ae426b82e109ae0d0427e80430022144c3c890e3057a217a073c2c50022010c5198a5301cb135c1a084fd10e501ee03d86cb06320394a3681270226204415d8043025607b40cf84f50d421a7c2d8862101ce319407e849b0e161cec05c87d715d9039e0738501273225fc37c898681cf0c2426c801101ce029c10141ed8226204400881ed0a0207d407e849b0fae2c320fad3991311044e27e8495091a044c41689c917d204ce24a848d2732261a093c07b0d9651b407280430266049ca0a8811037a07d424d8a07140507d6503894c826712544ad4127859e02944ae40f580860b3c0fa40e581ea01ee072807b05fe140443040e581ca01ec280812709b20b2c11b86370266204406387b127ae082424e939915e104ce24a813313550b2e03d80e5024e13640028341059650ac21d42cb868212345ac81338662191c35441278086049c4aa84950265049e0218011000a0d04246885f14561f94a1587790f1a28a2072c07b01ca17dc15e80e501a60cec03d8501008608dc278863705960b5c06387b10cc610e4093892685af125410442cb80f6140407282bd046e204416a8495105a26d211bc50f023a003c104849b27322bd2104d399130107cea468340826707cc51640e581a60cec02180e50682031c0cf84f50cc604cc21c89270c6e049e9eb94c7116e0124927812721e646e2099c0430266010c4a541f3833e255424d849d05ae28aa072c07b0086125415e942912a901ee10480e509b201ec0ccd4d918c901ee10480e509b2004403d8341102206644df407b8412039426c801100f626fc4c981f303331efc4c7407b891a13f4104807b01cb010c0088a251466098417f89b906521d2c39c80e51736258c1678495093a293c11b8a3881cb010c0088005068213f42468a4b285606640724209802208240a982cf092a126c0638911035e2b2a104c01104120d044bd42098596004423384fd091a0c040f681f304110c06165807b89b200140218011159650ac289913f00f50b2e0218011057a2e6c4b182cf092a127452781af14710ae602189fa83e7010c408849505aa07d20e5c6111405044e008899281eb0c640698337000a094c9f0407b83962b0a021c07b03e6010c07a82850a020b3ca7490d914ad03d6089804300f607cc54680f505721e2a089c07b03e6010c089428580222a3a021c04300f60b2c180800f00f6010c142801114d217b456b4285850a004403d82cf0602010c1a181530a1e2324488864527ad0c0607a878a850b01ec1428043059751841b6428580f600444814043850a1404008807b059e010c34584d709360c2c24a849d0f16204416585130f26439c348862127ae0c0452e42cba9d22982021c3f700f60b3c02184950f16204424e8285059651b45338a9d156e0c1c130935d0e6e08da1fbc04300f60b3c24d82850a0213dc16585e715922a5ca5c833111850b2e15d8042846f4f7c11b93d68087010c142807b0d16140424a88110a7d0ae6192843900f60b3c27b887480872aac03d82cf21b207cc021825d28de296a142c28501ea204427f94e9002229a2142c12300222b5c03d840d059d05160088ad68247004455640f5892a01ee091869d21b203d403d8969024603d4165850112f222244b84123850a048c06983f706860512142c0f50246034c1fb82b9059601ec142897d10962682142c0f50246034c1fb82b905960a142699181130d0fde07a8123059601ec1fb84d52852267a091c123081e103636588c8828b0ae41928728824702943c582cb01ea12640a28011024610344da44998576103e07a896c859703d420742b9817621442e9860081eb126416582b9068216e407a9061065a13f435485130c8e1e4c54e8d33152903d62d982b9068216e427e82b501e916e62dc85b305720cb42de84d505862a122dec3410d52191c1618a7e8b7316cc34182b901a600140b8826312bd16cea1482b88877)) (q (ReplayFast.packedGroup 6 0x37c9c2401181d213b415e8011033e07dc0f780e9057a008c0cf81ed028a239c089819c833f051401180e909da4be415e88e7064200bc3b0915b069e020405080f9038606b40d7414581d213b415e8011033e07dc0a281ef83124e1416e93ef04ba2bba0a2c0e9057a008c0cf81ed11ce05120f6c011225e4d446a3873527de194412e8348833f008c07492f9057a239c017876122b6020405081c3033e2ab20e1c4ed023a169c1f9402381d213b401181c302324e1433b81d9a4c6118425e84090a35070e074802321b21b2415e88e7033a070c0c6c18d0b124d3c52c41c381d2239c15e86c9004643640d0c19d15562a4460383310fbe439c625940f15e90676556873112322b5a011c2bd01d213b40088677038607dc12e8023023206249c2846105ba4fbc02291ed27a1008e07484ed03861c7436482bd11ce06740ec80230b1206820ecc0e911ce0af436481c30289067612e819d15ae072e398891a833b176c0ce8b84838703a436482bd11ce1d848ad80a1035a070a0d0c731034106b60cf81138e62179c08940238e62119c011874921c61b7a0cfcaab033e1f3487187670359070e07484ed06420d3c07c915b0d920af44738aad035f1cc456b81af0af62b2a0d7c6f716c506362c48a9c828b05140c681af222a067a0d7c75f0e8e06b20c6cb5d031a4f920a2c1451709068637b8a96833f509c37941138a0a044a0cecafd16ea16fc30f419980220cec6a3825d0fe9065e32b826a8227044c355419395562a8c3a38a5a831b2bec2e18b7282ff0bec91a8af72252184a0a2cafd0e8e2dd2099c93f158503a60028a8b058a03a2091c005026103a615e804301d200140998e99028a2a6c53282d90b821bdc091874f158e18843d58119198a2ad42cb860a828b4364099c00506163a646664127800a29943a38abe82470c2c1a3875b095a07fa074c0e917b6010a089c7e70dde008a074c00515a60014008845515a9004600880e926f229ac08980e926f2004409190d905662a12091c11301d24de4008873314ad0476364853a822703a4473937900222a3a074c00514f20b1407440f5800a2b52074c005002201ec18e8117069e134493680e900860cac55f83050bbd03a6002937715a501ee0028a8a802301ec00880e901ea239c0898a7d0b120af4536411391ce456c185811325f61f9c37791c282271ba453440f5800a29e48ad938514ca02842e085a481d301ec00880a511ce03a453e889b14e903a603d8011014a239c30b87490e96438c8738c4b25f62b2a052c00522f21bdc563407b840a0b1405280110616239c556850500f609ec55140d38b8216fc57940a5800a0b145544011814a29ec00880a5050203a428285e901a61aaa074c0a501ce239c56b40e7800a2b4a052c01106860c9405280e52582239c364891726a22254a31887720dd03960028a78814b004405280e7064a4b041a180e481cf0044052832525820d0c364935111ce518c48b889501aa076443b8ece81cb1b249a89463122e22542b040a5802202942828c6d01a71f9c3778616814b00144718ad480230b14008407ba1b2096435280d50bf6179c03d40118022010c555912f0d924d44a318a6f0bd2245c44a80d500f704947674011858a0014008804318622ab2021c005155100465c188e71709001602181a10009003e1f18422800b0014007804302ee468a007c2c500f50016002800f2346010a007c0050022003c021819d01a6029486c913b13b6064a069c2c112d1029602189490b7e1a2c052802109ae509c24687d510321db443794cc801f00147388042800b0b1400880430a1e43d43458005001e07bc01040118022034c0cb804281a7010c0ce8979000a456c00794908023010c03d801123460014007946d02fd004603d8011058a034c3078043203603e489780a109f206744b48193057652e44b585b10e55034e06986cb25b9034e27c8043033a259c454887c80f7010c28790f5008639c4002915b001e52343c540118246010c0ce8011058a25ea021c60f022603d407380e91036140406984d701ca01ec0218cc10a261fe44be8ae10f2616c438490e70db62fb43ae80f9014218844f0837f093a23ca089c0f501ce03a440d80d300f6204423a811d133d034e08980e901ca01ec06980050682003c18a825309fa039c89189850f26067c349411381ea044c03d85f71501044e074807b00860d9450840f580f60a12074c07b151a0394a3680e901ca01ec07a8113026609b40a2881105aa12544d3411380222d544d482cf093a125459f81af16a103d6074807b01ea049c1a084fd09b20394289879102261e4a07ac34109fa001407484d901ca01ec9ca80f4828b17dc56e4133859e17dc4cd41278bee2ce2089c77321c60d0427e800509b201ec16a85f703862cc207ac01116aa2cec44082d5168d03a6072807b0086286ca36807b008603940748951059e127424a863714264f5c50b40e9808601ec5088011143a039400282d50b762852072c0e50a0201ec0738a8700f6126c246834110224e644be40e780f6010c4f540e5802201ec5a680e5093626a2072c07b00222d34246834080f701ec07280e701ea044c0748127004204cc2778835112504ce0938811284a09d49cd8986824f124c24a8501023a04cc0a28cc113050476249849509b21404069811d028a) (q (ReplayFast.packedGroup 6 0x67c0d0885b031907360d0826f039a02c487a8325831a0684a01832509de067a0e6c1ad0922073427984ef031a4684a01819e86db068408a865b1a9e1f421b4c67724c50d964f380fd14ad0d262e18a0083f3091c0fc824a82eb07f40ba4339867222c21a0c6690d6e284219cc90f00924ec2198ce510bfe3952197c46521690cae941851c832306443f541ed833206840e6880503d90c960cc818d039a50940d0430f861e36ac76481df1d850c3e1878da703c23692187c1e5105d0c36186903d03be4022186c1e503c63f8a183c099207e291c70243018d6a0f0c1dc909285e30bc443b82f59bd6056c79642f190ee0bbe0b081591ba90b8e25a8f6c85c30b8484f84731eb50b8623784711ed10b6616e92b685af282c55e42d587da16a40af81571b850b4e2959152859f179c2f58b24859b2adc35f8aae859719dc96742bf896e45d215cc63d0fa5041e1968106856710e4220812c854f0ecc15383bb076a4222153d09d078241e2142c6c3259d0a0e99c938902590a069f280f484f70a9c2f385070b820c3c06e911d0c0e0b4c3e7427986ba048a118c839097e48020e3d1650d6105d648380a7148501ae2e685c3038d01864478a5f0b822b02014c175004e16c416282f505c600a491d8221034e0bc403582c104f100a60ba82c1226200240358061037600a20bac2c104a608f4162817521ca009c2d884c309760d74a5c851d004e13340b884bb0a4608c45d6841b0da509e6014827900120bc213cc029281a09d69f48bb883630b1413c807b040a09d413d810d0362208407341b181fa07c4129831509ca509491485e503ae18842d882bb044206bc13081b084f709e40f88253062a02ec3968a51043d09e60db82bf04eb4364291426d82ee43d40db942500f509ae182932a84b30f5c21741b5889a06d48b881fe815711c47dc4005800a02aa09bc005026d093e0028740848700146b34237800a51ea118c005172d06de00281b6845f001474c4225800a31d210ac00523750826002914a840b00144bb4203800a262a0ffc005094107d600284a483e7001424f41ef800a129a0f6c00516b5075e0028ac6839b00145bc41cb800a2dfa0e1c005110506be0028a9a835b00144dd41a1800a2e0a0cfc00516e1067600289a48333001459b4193800a278a0c6c005145d06260028a1882f70c340bd414580c2361a09fc005157d04f64fe8195155904ce46f8dee826313b487d80b0824b0bbc126411d880616642cd811903ae04c40999339023a4c1c9b8825d037a0f5c09280d5176904ce098859b02321b0c42e850b0b2a04cc53d8a7314de16fc27091a7122e17844f486050152190c3d44133826604c420185990b3604640eb813d0ce6233209ec0d504b6049476241338b3604642018a6d026221742ca840302660ce4548413388061b0c12780210a062a5406685eb25fe1dcc3d386050b7e2a72098c59b02321b0c1a1825b202a00141eb83cb1c42223482d8673026e41ca08cc6c30232049a08ec4eb0239049e19f91908233194c9be411389da327a087c00514c9043600289f881bf19cc7fd40b180221e2c0118087014a037c058811311ce0af4540810d15ea2bec486875e821b0294008878b0162044c15e88e7010e037c5558a9128222ab2058c119245a10e40c49385021a0b7c058816926ca043c33688f6822700140118087014a037c5c18b7909ba2be4008878b000a2e0c18788a10b821ba48e3883d1639037e00281131551029601180a5010e064a052c08700221e2c27c88e10085021e01180110f16021c28484ed0a3a1b2490488e7014a0af439880df024e299c53086f714ad049e093934f0395049e39882cd15ad03a69ff8aca81bf10e406f40a5804600443c580870a1213b428e86c911ce02945338a5f17ea29a2052c0a5269e04ca052cac126fe2b5a043c127004600443c5813101d204f400280110f16008c0438ad314ca2a2c56380a50b82137443690de82630454093c02300221e2c09386fd0a661af43ff8d46824f00140118d6715aa00141668a64821b519c0b6918d01622272074c005024e2b4a04fc4092049021e0028ae4805f001455a4023858a00443c590d90c0600bc00280110f16008c32d8a091141008e00280110f16027c04388a1057a2bfc80d912f090e081c08681eb01d2008a043c0110f16027c15e81f10c060c8422a850d067e437c2648631090a49e444e808704f1027e008878b013e282432d860321b20454017c4ed241200bc00980150a121474499842e822b0014450409f81aa00443c58603064209e444e8487040e2b341a7809f24f2019c002860300221e2c190818921b20e34217825b241204c47cd867b01061cf2043c1f1064200443c58171067e437c36c91d7013617c49128087044a0af42ea84f7079d03a609f806d090d027e08a810d013d008e27c822f002a0e8c039853b01d2184c01185ce81d313e40f8822f0d060c840b8912922ca27040e682431d95008e31786970b5e0092008c2c3058a0044074802321b2044c4738a81151a2a3c9a78a5682271b2422340238022044c01180e90ec202844738011150a2a3c3b38a8c822703a43648113033207b2089c6c9269600bc97c80810385008e5468a570e8e2a12008c2c501d2239c15e8023122e148425e801121b24db406f81a1031a067206fc4ed0232) (ReplayFast.packedGroup 6 0xaf416181e7127a08a407141e789d24d3409e9109018e442c18881d91cd211cc74786711d21076606e8ea102f227bc4f6858913d507260ca8aa4830b11c42378f6e8207024c27480a302d64d3415e82c301f6500446781030a3a148425e840908ba038a081c4e9269a19dc0ec80e281f713a49a6842b125e08e436480e3827a02ac4f789eb030a1b82055c195154a2aac54886b91501028e0988092812b02ac7944093857a0b140218095012606ba04ac2c30539024e1a190f5046e06dc0c4810d036e01ec1a6874f0e421bd43a4873f06860ca40b4816b00ea09841098095024619ec33b86710062040c14a80fb18ae028c16d809301c5040e130816902a601d414b81e903ce0ef42a780810206183431487b70f0607ba081cf9108e60dac06340fb834a0a540e48ee31e5e3ca4372860d0a961ee4314409584c20d343a787210e96439c3848749065219fc10d82d10db62fb445782db0b46040c07d80a3012a079a0fac3af03e90dde1d7837686f70ebc1bd4379875e0de20f9c3af03e507be1d781ee87370ebc1cd402f877e00ba1dec597005d0ee61de802e80fb01f4017407780ee00ba1dbc497005d0ed6247802e87630ee40174369876e00ba17ac3b1005d0b9e1e1802e85bb0bbc17a42d1832a20ca0fbc1f103ed0a761a180b085234ce40c0428b89ca210a136c4ed202600ec3e4423985c64f7208bc55d0d310426063946d0041021e0438a3f14761b0c084865b0ea64b4c80a832b159a01c48b6867d127a1a52043c239022e048c21c865b0a1a4864084843d0cf619dc13680871256059c87a846104aa4ef42a2426d822e10e421e81230cee19ec286865b0902059490c83f323c200c409184390d4a09b4219928722c63f0414e8b110a5614d48af8fc306d21752136c44508ce0ebc9eb84311f8e3f0430681f30ae61df43dd8648834310a42578424822f08e41f98109087a045c8f0807b01ce081416881d6822f08e41f98109087a021c073810d04da075a084c109030210f408b8119036e327c27b81a103360b0c0024239887a010a08bc109087a046408b83b483f7486421c82388213143432d86c3080604242b6811d03f614641f686190a7907ee32d86c3021215b408e94d5085d042636194d5087a28fc12d883b05ba0b9c51f84030d86143414582910cf20b0c0fd8109000a05748df428b9476196c361828b0cfa0474862440d8fee031c9b08020881706544c889f287ff195450243f788e211bc7a743f5a1523d7c2438473018e15a401043e19e9a11cc82c43df8b5a133a0a6c3df0a4e05341f083ef87ba0ae4215845887c303b403882c50dcd053616282bb058205321efc2c505760b0433c814d829a0e5e1068396829b04ac0a684e70c7d0cae284832a878321dc3d743bb8bce0fd21cbc2bb0295016e45285e70a0e4b0c00291e9081630ac215802f21b20eec9ae87e30dd6016c106878a80b70e5c21184ab12ca016c4bc43bb857625aa1bac8fb005d05d636781ae80d7176c0358e77127605d21b7c59300e614248a9421d843a17620bac17516150db60b683c086a70d4c0ab815f1b9d0d4e772815b1b71020e04183e1005d0d06000870320d60fec6ee4311872e00ba180c18f036e01ea166c153068101fe03f802e85730f7c180802e853701c48ea42858c7200ba0c0c181036e478445f8522830306dc9bb887e829f0dd40174119808606dc1a190f4817313bc27283110e12439c421818127ee13143ed402f82321cf405c802f058a053c4f8896f050a2adc35386db181a2a0c07c8ab10d9e0ae2142c02f09d60a143158a82850b02e40a789f1280a51b455840b985822a0c162896f01721c1c39f8ab3050a2ae414d82bb15250a1601780b9156612444968ab0817300bc36782bb152600bc0a789f106121c443ec870b0e760b141428005017218842b48aaf19b62ada142d4d5005d08d60549418837350bca1d414f805e0464367852102320fc415d814f09ee1b3c969873d15722a4c3c5864700620c4c18b90d925864b6c9b6840b23fe06e41b7833706be19cc62482c10c36245c08c8011011a1cf418b8171098208d45df41b98e7a3f4c52e85c1156d053e01792f90d9e046655083bb1572053c08c82cd005d053e618802e823329c41dd8ab9023200bc39e814f156e330447389f0829f0464017833f0e7a21c44f880ad06a62aba08cca5d07de04644f888e7005d04661f7802f067e107455b873d28062abc0a7831b09ca0d0c08c836d037217441948ca30142527a0a7c177005e142c142814e87df2ae41ddc3ef13e20fdc1dd43ef8e7a32321ddc02f065a1cf41f783ba87ef436452e873d23010fce35e812287df1b2497c43ed896a52521e7ce0d08e6371a1e0c2d500090eee55b8859155d0b36a6982cc87671b2431b8b2b0fa6530c292852086db2a4c182840321ba2ae219ec38f29e60e32185c33f26850a9e042808d00ce0f6214cc6c501e907b607292ad01e90666153873d1f4106361618022831306340cc83030311063617f83090319027604e82fa839b03f40538eeb251a39ca0e5c16f01520a6442441a18966072c0e684f309ee0ecc0d683b5033e04540d0819903da0c2c19e836c876b47840db43b3839a0c9616180b0839b43d40db83248397072c0e68199036e0ecc27b90f48767072c0e68199036e0ecc00891e08767))))) (q (q (q (ReplayFast.packedGroup 6 0xbc07180991fda157402c804907f63fe461083911fc2111422b847d1ff64694306857d052a07fc2a9864e81bf013c7f7805d1be2014c79b815b01170f1c7f681050115013e02e8df100a63cdc027815b076211c409b81f51ff61df48e0839b0aea05a2029c05d1be207a47f7805302d63fb401781d91fe61c7c7f0857f01be0e6c3b281c501d1037e0f48fef03b23fcc23780de83d301746f8816b1fda00bc0ec8ff3079602620b5c1d91fe601746f8816b076242fc7f7416b83b23fcc1e38fef01be01746f8816b026d076602e8df10b2a40bc3ac81c51ff649a409b8fee838b01740b58df081d3459c0fa405d80ba026202fd2e11d01017602e8efb038a0f347f780e903b207141e68fef005a017402f8efa83b3119c23881e880bb0714016805d0856076400240e9838a00b402e842b000a03a477d81d982ba3dda074c1c5079a3fbc074802d00bf0f5c7f9857507a63fb401d92771fc2017c1cd876522ce07cc222844903b107a65ea8f3680bb00b421883eb038a0f5c7f983cd1fde15d40f48757238207bc074839b00ba017c79b82a91fc103a6237847101d23fea0f7c1c5079a3fbc0f7846708e2097c79b41ef838a048c1eb8ff3079a3fbc2ba83d31fda1fdc1cd804d24a23bec9ef82151eed07a60e283d71fe60f4c7f6854d06ee1d5422284491df607667fc828d0e4d07160e28fef06d23fcc33d8ffc83af14246ee41c58752026446b8ff70b0a3fcc1dc8fed1a3217fc7fa4185a4d640ba0b5c1611eed05a63398ff2822f19b47fc41058892311c89a81ee81d30ab479b40e385ce00bc7f981171fd9032628484e70a3a19dc9d840ad806205840ac8dd6814706141fa4081854e020a019c4ed00224b4c3c5401f8066007c55281d7015a04c44b980a304d100ce0408a61015a007c0eb8131019200cc14882c68193075c00f8aa5015a04c44b98ac9060a09a43a590e719b62aec0eb808710ba0edc56240ad803e2a944fa81c9060602b48748abb010229840718acb069a1d3c39087ab0dda03243a881f1067e03a41de8609038a07a2074c85d03ad02b600f8aa513ea038c56581d7039201f40568ac928060412056cc3103ad020600f8aa503ae03a44b9813113ea07240718acb11322b240b4807d010202b455d416983fa007c12e80e912e6075c09889f5039200b46ef40e9803e2a94134874921c6075c0b486c301d105a600f8aa50336054c0fe825d03ae2234134808d0e921d3c87186f501d2325c082c85d1575007e00f816881570ef428f401f83ae04142d88c2b1592211c08281d70d9e02ac00f82c512e601e414983bd011a22347258253259a0e6453a40ab83ae16c461580ab159104160eb810515924c1c56582bb27ca2a5a082c10502d30aec54b410583ae1b3c9f28acb07e2469c04389f5158a4fdc3ea876d046a2aec42e807d1ef60c4471d82c50119038e18190dd06860722055c5bf1575028e3a490e301d1024e0f18dc2810310ac9b8402d858a0204016809302d20af4051803f01560e341c884e90a5e14ac9a683a901f6199c0e540ab805a024c0b4816b0452442c08485dd0ce202aa051c09302d60414016808103b2028c049816b0472038a130cacd25a508e633b86c30b4227d45528c8d15950206049816b02a600b40ec82390cee05a404080c70ce217741e48461057a00c436182c30b4211cc54b8a8708862b2a11cc5211fa23be41e982251f69086e4f780a91545084e4f78aa310b62aaa0ecc09303b20f5c90b41d9805a024c0b4867b0ce6076428e8acd2202072a0ecc5092966072e2ee80c6829f19c428e41478636328a071cfb507723f42055c66d0fa502262398f288103020428480fb0b1a0f3417140818a12148428e83cd256900b6051802d01c6024c0408c31027a27bc37082ff058627aa040c9ef13e627ec27082bd13da102c194826a805b022404080e30146024c0b582370156051c2738105005a14841718530828f06540508147018e053c49e8aaa829f02840a380c70ece021c09e414783920654062850307c610dc0ca84e302de137c0e58707155625146188681027902ae0b48093011202ac1e48081005a0b8c49b80c701c608dc0548e8d08e239aa055c09302d602ac0e4810589ce084a055c0ab01c608dc0ca80a9057a0b0c5488a8104c20c2408284df0e16112496a40ab81c608dc0b581d88113038c0b580ab00ce022401f8039043608dc0a381c9029e076616181d90152399a0ecc105032a2a020a3c0ab00ce022401f809302d6139c0ec8146843702ac03380890126086c27381470872442a10dc0930146038c4fa83b5018e24f404382c3057a27d44f789f313f6086c39884db0eb502ae051809302d202ac14b823913e90a5e0e48239876a03ec0634237832a2a8a07dc50901f502ae049816b09ce02ac109c45d03b3118425e86770a3902ae04984e70156038c051816902d600fc19e8c25005a48dc0f380c711fa12f428e82bd05864d3433882e1027a0da40ec8e8f08e639a2055c0e3012605ac17180ab007e079c1c640ab81260b8c0b591b70126148405180ab0cee084a055c2c30a420af436480ab043706544f589fb0c4e27d2055c0ab13dd084e84a82f52105079e273863a8207402417a900081f7120c25a934925a5038e04980a302d6038c15e82c301f5038e081809309d2028c0b4816b269a) (ReplayFast.packedGroup 6 0x4342918301036e02e408781cd014e09e43fd80428173054c04d8523021a0c04043812301721b2c07386a728061c1c09f90e3036207b205cc09b021a021c08a8043048621540c8813f2856007a04dc08701ea048c04d86cb03020c24021942900f5026e04381230da2039c04d810f0b8202e415d81ae8173021c140409b8246021c368817701ea026c0d881e901c9026e0a982f500f6039c09f94270f9a438c09180870da203d415d935d02e9016e07782790136067c02d80b9076e0082077c27909da03bc2848c0a81df09e4961817f0416094c04d805b25b6010418b817106ba0d4448b84c12482488421a812d01de0a7c0a540ef8a420fc443b85fb25b60b741e994c3057603ba0bfc2bb04ae0cdc13c92db2586010427683f1062e05c40d5892f122e47b4a4193ef03ee1304920817e83571b3c13c419f841a09e20c4c5fb0bb6018443b8d768137062413c406d80da026a0c4c6cf006504662fd82f081731b2c09186cb006602e480d93ab225e14849b69483050502e6365935109f20c5c34f81230ba6172496192db00460d9c630821d297a4ba419a93890cf21dc439381d481630c2409180b1021a046405c819f045e215409f40b1861206dc058808707e6010c0e180e700f60c141a6874b21ce509c09f90d9021e170434786230c4a06240a5824f04ba3c820c4c34d0e9e1eac35282930cba00c430385790bc606aa05cc309036e062408c810d07e6010c117834b0e961c24873807b280a007c07386db0eba03e431082e90171067e0cf9403041104c609880ca86d70b9c70a4237846e27ca1a4c2e7005e422a19fcd5505ce2f12199cf6108e642aa184d0f5061202c48f04023a6f2008a194c01f280a01ea08ac0870229027604e83de86334ffc2f3911e862b0c240898111023e4de4002819b062a0a0c555431586124de4002819b15460c7496080a109da0c3e9a6876715590c2616182f5836e0b048f041a983520ac216dc05d205d0b461fb83e0843b159410e41278b02167480b90d50ce6049a153cfbb02b23d7206fc0df005e0ec47d442a385460ec4017907c854738ec17a8e2e853b0a7471283b120e90a7601782f51c610a5e23c92ee8307145c46841278306049c8a742298d32115c009c52b0452004c8b14215842a437213bc67303f5097e3648b2a84833cf46e881df1e89032628480c90ea610e40b3858c846b08d41b482e71c6908e6284925504aa24da11ace430762426a119c2331c520ee47214233805e0b9c843409d813a133a114c52d070e0fa2111c34913cd085618187f08407292407e81ff969603fc50d41fd82ba379a0fac3691bc507be842802f1c8104de09b8de682330af402183f3040a046408680e709ca1b7403d41e9866621ac073810d0b7e170409f90d9021d07662e0896482f703e40bd410382060764102805b035a179c3e3894a8207040c4bc41d9840a25943678198839307c419d8263095100a6129833703e20c541fc87b5005209c4886821f110a4c220ccc19912f6141c0e492dd0bf6030c06a85e71dc107260028be902f225ec4b689790bce0c149ed897a83670fec22b41ad92f606660cc8204833b0ed400f4199a9a600120c9c3111f7d05e6002816ba1b247720aac3b105ea3842081c29112d2064c3648291000a13d4467823302d61a0c0cc8c2b28da15a418c805b138a04ac0ce842b1812101c04682bb0cf219b449e814b02aa31e41de810305c206cc4c44155977e0ef403e81551b76366c6e8847302f225720ced37303250666002819302d6233c12e419382d6001409186cb04ba19dc380416b852205ac0ce812307e61b2c0c98bdb035905ae00282910d92233ca0a81bd02d607641638403033226a442b897c8333001446782ff03921b844c7416b8d92148436480050ad219e43368c2b282a0a4446781bd0856101c04686c9000a4c1c15d824109ea213c49e851d066e052c44a80c301aa0c3c2c9819902d60dc20ecc981133607260d9802a838b19cc2ee418591b211cc2378f5882d705ac239846f1d4905ae76b84711d5105a672583b91c5d055672483b91c5904de1dc8de0822f392c1b48e3a81d30c4406340df9bc60bd46f0401180221e2a065c1c913e9026671d846f1cb1022e361812680bb0174a59805d013200ac04580cb0b0a458c004941d1c22155c01b90f31c0242fc6e48e19034619cc70f80df0cf2387206fc449052a15f430682a30f7a450c3d9879f0b6e0df2065c58522c60024a0e90f3005e077c815408b80ba43cc85f80df013210e40458673159a032c95880e38cf2116a065c8dd087200ac11187fd01c619ec33c8f5102b6080c162920701961932071c02b0402077c81840df8cf6418a04cc89700bb01741d8808b8cf6388202ec67b20b5016670a83b120a9014e3578ba8809f090c42a402b80ba37c401582e71fe600bc7f6804f02723fba015c0531e6e01746f8804f1fde056c045805d009e3fbc0298f37005606148d2402b80ba37c40158efb009e3fbc0298f3702b607d43be86ff01be0552015c04f1fde01746f880531e6e056c02c8ff305ce02641e28fed005615340f18fe100e6164c07191a503ea1dfc8a1837907d6074c00240e380b23fcc02e8df100a63cdc0ad804f1fde0b9c04c83c51fda041408b40df852609da02cc04f1fde01746f880531e6e056c45c8cbd01be)) (q (ReplayFast.packedGroup 6 0x6b206cc04309d216040e340bb8d9e010a057c785008501ae9a680428053057436640238086130425c851d09960be42638923004601ac6bc80290d061a140c4402980860bb426084b90a3a1a2417b86870d0a4834123876f0499008e02184b900d60d3c0c584c105f2132c263851d12461a0c3428023015e001406c80a106ae02ec4629451005102ee02184c10972147417c84cb098e060c49183150ce202ec1e6852701ea17743fb40d9808612e4035834f0316010426582f9098e130428e89230046001400082f70d06036412d822124ce03f418a8c8e81fb1c9c8f786850231036602184b909824d7a035c06b0086130417c84cb098e12e428e8183005a0af40a986890d0e28d433b86710086130417c84cb098e060c00080d9078a4954397810f020a1b5469640d98982131c24087f701b20aac0f286d5055e234a06ccd4508de35ba069c18f044501ae02184c105f2132c26384b90a3a060c06983d300d6000417992e126760a3422d93c881a7010c26582f9098e130425c851d1246001407e81430176034c0ac8bab01b219ec5e540d98086231c26381e1176e01bc15482392305034e02184cb05f2131c26084b90a3a248c002816101772ebc2a1815b18b207940ef8ca10e3e322a035c04309960be426384c109721474491800500020bdc341868501b203f40a181b90256499c11380bb0a8601ac5f28ca5127608046478b09042a0d7406940bb831e058405d40fd82ba057c5d740d98086132c17c84c7098212e428e8923000a060c00082f70d0e1a0c34283cd07a605149d980fd02aa5144a3c8163043e041c2a18c2d19561684654827301b1041e0cd8043098212e428e835d059a041a0b1c04309960be426384c109721474491827e82ab010c26082f90996131c25c851d1246000417b827f044d03f634185db02aa128c111818f01fa30b20aacca502ba31120a2c4c10972000417b82f90d06131c0dc812b24ce089c2e2806117f1050e6168161174d041e02184c1097214742638c3b0ce21204628846f0fed02ee34182230bb62f3a050c04309da0c841a780430642008c0a292750286013408382c7245e010c19081f102e21a6c01191f3018e028405d800524de17740b08bab08e22f0a0a7c1eb014105160218023020e01340e882c68287010c19084ed069e010c026802302860024039806f056624da0a1c0431462013400a844101da050c9198663008614242424143808614242c88593091504fe03684ce82534c4c021412382464a4c6ec412382be056c773404d8086008c083804d058d04560218321262502d61db80c6809b010c011804d02e64e24a29404d80860c84276804d069d02b61ee8284809b010c05a804c81431d84021404d8086100c19d8293020e008c19081f109da05c411590d9000a028408a81c905f610d41508445053e237406381290cf619dc0c58661009a04fc1db8145257a02b403385dd13860b840ac812303c23d22091c46f03c23d0a056c3b7015a0f7409184731752167c9ac81431b9605847914143834600dc2ab837b0eae17f43ce81cf0c1a3d1a09fc1f1042209240e041298086041c0b88023064204540e481f105420cec17d829f11ba031c222843501424364002829304561984a618521009a19e494a842f0252019c2ee81591ec211bc7b94129815a048c09481cf0e36450c239813f1b8a372c01b855706f504fe239812d82c23cca094c3cf02c2056c78f41238ae615f404481611c0d045602180a10676008c27684c709820454165845a822b1a2417987270ee247bc0d482b10a5619cc331811507560a1208ad15307b90286021833b00460c842768171014207248f782f30982053c15840a180864ef486c833b020e07c405084c1022a19c49674115808605c419088eb0d12130417984530046001427682b10a4e00d49338385044e009405781dd02860e8406382ab022a077ca89411582c2150a050c043277a43640b881f106760c84475810705f60a8414f81150142158c925943704321d82050c04303e20c840b882a106760bec14f88dd08a64ef422c88eb0046089c091867b0142023421788b3057102869de832103e2089c091838501420092091c0430cfa4ac429040a180860e149de832103e2089c050810711ba031c011800509da05c433d812325660f4c28a85dd05c24ebc17785ff04c9048e02188dd018e4ef400281850c2a085c0cd8aab061e2a8a08ac04311ba031c22c832102e214ac29a838f146a19f435d8ca3015e07741d083e908ae14540c2410f918e208c5e540b5816a1d82086c1290085041e404804281eb019c031934881cf039c0aa904e81df19ec15140e782aa00bc70940e5a77a18b404140b9887209541d640b18012467204dc00b001200e445d407b85ce415a027d255177d010e0278205058a010c0918343013606041a1830900f60bfc05890dd01e9013e072804301ca048c027809b81621b42027c0b9036e03941a6874b0e12039c091809b0fee406c08680b106520edc02786451989039e07280b901ce1c143a6834d0085039e07c80e5017206dc091809b0fee01e40b1847308da01ec02182ff0162041c07a404f8086013c09f40e581360aec05c81b702461fdc03d81af28420a6205cc3090576063c08683090246026c3fb81af05321244a10801f186e01ea04dc1530136) (q (ReplayFast.packedGroup 6 0x1dd437587250fc605bc9ff89ee812b312402382d31479024e16280c70ce619ec33c85990302454c1e880a3089207d2044c2c501960ed4063404f805a0b140b6808901be0ef444f804f018e024c33981390bb9024e5df8c230129013e01682bd0616013c07d408981b60224064802d057a0b1406380930cf607140c04093977e495478e85dd012a07943388dee8113094c016816d02360af416182c525560a3c9de8c49261228f41049127062649bc06382e300620224239809281b700b415e82c302da04dc0d1830b01f649545df8f9d258a011c108818d025e110436c858d01b504de01682bd058605b416280c70022393c09b818b059a07141808bbf051e35fc33e915501590c0691792550bb907161e581c485df4aac147852918910b3633885dd22a649bc2958c49042d04de0c080e50a222f0206fc02d058605b409b80df0cf619e41858ff1006607ac72741e9834609342c6417d8152434c0be40f5858a00440a980f5059a084a052c2c5059607a405242cd846e255c3e882ee852b3efc2388f32850f405c17c4285828605da141c0d50bf60f041a24277878a02ba137c4b900460772058c0b11bce0ec47dc42518922007a11ac0c704560082011c2e5004508ce8ee81368027020c00982b8845b14dc45683fe84530aa444b80e682d7050c0b5867b039905ae17b822d0412021c0a181cd0452062405d825d21b205ac16182bd019604f41de831915022aac54886b913dd05ae0b5825c845b19e433b816884530bdc09b40ff8ea203fc06741f383e644d41bd41b7836e0b9c12041ff861a07fa066c0cd14e5080e1b1817681eb0bd400880f483ff0a1c6f940c181e603040e14045808a01240e1410186ca17040ff826f0202080a0e7cdbb06d236da0dbcdcb077237420d2c1a505ce00bc69541a597920ee45de40fd87ca0f9c01283a3003903ae0d18276812302ec105407781760d7a028c25d04a2096a00bc18f13ed000e03e8003046a19ec7284003802e000c1b98232802f19ec16694b280070c0407e90f3050606dc82081a500a201dc132906520d6005c44f94df040a3c3c74a83a5257e21a47bd92ef0ade3d9c76d822d00060a540758091039d06de141822906020c3c41394b322d60024a0e81d707f606da141c301210e161407e90f3207616742af81df2005081e339820684530c041878827045210bc84042299166068c1148285001600248b187170a560e2c2288282861f3594698855d08250c2e339867b04c103f61808e291c8615742c280fd17420e3a07ec55d179e209ca59916b00120e440eb83fb01f90c061738e291c7e2f3c413830100060c2623e82970b1e4bbc114916300120a1214bc14307f60a5a180ce3f0b2a209c180814321e60c240d1834104c90c2620692bf08e6374a180c5950e0643cc1324229845237d217dc95d05f628820fcc33b03f10bf672083b1213101ee17e83b100f50bf670983691c2d05a61a4816885f704d44fb42a9823241440178e1683eb07d423784711ea907d617e8f5283cf389c81c81df200104de09b82e7005e3eb2058c2e703e9004e00980b122d5004e15488b3006a10e40d1819f067e133c009838f0d3200240f342a999920e2c371838d0a562e8415c4293826210bc0a182c50b02160c117825b04ba063433d829302fe031c25e82f90bba00b406f81f102ce19e415442f985ea0c4485342f385f20b1417c85830062160411782f304ba063401682f51ca50be62c182f30cf6023472c41f183e24ac42c385810fda5074835800b00120b6487c42f7805a023217ac5e702790bce2c183b10cf642aa177c9fb15562b04181819521d10b36166818085db050c174c1a3017605fa116d0411db608b485b42e39f1a3e2c2ff8f8e859b07340a1842e8597102c10941cf8dae1c6c0e740538346131425b82070b56120c029817483cf067c0f3833f0016277215fc439057d04c633d8180808704c40214127824e010a11cc23900850326064804284bf097c02140338066010a07dc0fb00850b1ea64804284c3098402140a38146010a0f3c1e700850afe8db804283af075c021408b8116010a159c36f008505360a6804285630fbc02142af872e010a136c26d00850aae8a380428553224402142a186c2010a14cc84500850a4e1958042850b0cf402142838672010a140c3b3008509e6573804284ab4ccc0214253925a010a127c8cf008508c61188042849b0b8c0214249857e010a08ec11d0085044e0898042848f4df40214243922e010a117c555008508ae41b8042844f40540214223907e010a0edc1db008508862eb8042843f2f1c021421d8cca010a10cc4030085035e06b8042842b1f4c021420d912a010a105c92f008508264878042840b4ec402141fba5b6010a0fbc569008507b6a7b804283d7530c02141e9a6f2010a0eed20900850756991804283a34b0402141cda5a6010a0e4d2cf0085071e97c80428387404c02141b9a1aa010a0dbd20b008506c68f28042835f47a402141aba34e010a0d4d14d0085068e2848042833f139c02141918a16010a0c5c42b00850626364804283071b0c02141818a42010a0bfc51d008505de28d804282eb146402141738a2e010a0b1c515008505562768042828b13ac021414389d2010a08cc2e707723842083c30b008503f602185090cca19bc0fd40f58bce) (ReplayFast.packedGroup 6 0x62c0a1867b057a19e40b381cd042a0544a0e401d8002007401682b9081202b200ec001005a001e16282b9031601ec003825b047a0ef403e8d9b1b5603746f340078572062c056840700060b140ff83b106d237dc6cd820100f60974651831b06460c4416282b9031607fc1d883691bee01ec12e818d003a2ec405683fb02a6050c01081a303ae159c39781b5039e012448940018002014451180250096001c0c5804680a30004012818b049206a2025c3c7028206a2012c00103160094003804b008f011c183404b83160f2401c802d010100960128000808f0acc1114025831604c200ec10f0daa156c46040078096001c00e94df0002011c9de889f1446152416082c30e5a014200ec04b000e00041c0818b004a0e741d0801c804b050c01285cb29c500760258001008e4ef4511854923aa0b0c0c5821f000e227c39693bd04fa0e0c02a801d0166035440a8051a3ba3e7200ec01d056e052c0c5824d01ed012e00080470316012c1d08083005a083a025c001031601140a180250aca080a022c1430089011e0c581430b0a0f1c2af8025008b0f94866810b05550006000804b008a050c023835d00a200246ba867d039a4bba028c35d028607341d34001809646cc0008045002a014402b8093014a05ac02881a5028610b411980530112013a052c1bd115606ea049c2c30512024c12e82a881271cb41194057a3660e9c1d28477001214ac12e81c118921cb4161823280a7068c038847b027e15c2028c25b0551012e022801521e6012c88592ef257e0144010878b018e1c5416282d5020501460db80bd08e60ee41738e2c809700540b5804785ee011400a82a8808b52cc0d181430cf605fa00ac139002a01142c580470096014402b814308324a1c03880531ef5015e5118035080243cc5d88f7b0346050c12684ce80a315ac8358ceb0ed1012e94380091ef6012c0f68d75113e0812025d50507f64a1c0048f7b144643cc5d881d70722021c8934045802a288c8798143008a101c025805125de4afc20680bd05ce0f3c0f087891bf901468798a231762102420383fb0286068c04b82d900ae014465184210a560b94049409784ba015e1ae817e809701141fd8015000207b42b5804b277a06fc47780250b1e015c0d181d702ca48f202bc4070286103402b82c5076e040a02bd2bf10d210243468a2321e6096c028810705d60c9c02b8163058606648ee813280af0fec22b816d05aa02ac4bd4045802a011402b856b19d6087a036c14303b9011651190f300aa0c1a00aca23002a101c0224057a1e6288c1834015802a417c0368a2321e6050c959809703da012c6ba889f00ae081443492bf081a2f341db816d0185025e51190f3205d024e0d18ddd04e20e42036d0f3144615ac8174015802a14b47bd858b010e17d200ad287001200547bd81a321e6288c227839101fa09d46ee40478ac61502022c36b20b900ae1ed829c804f175412a85d8801f1654016800f010602e40168595001e020c06d80450a920794015400f801e011406f93f901b5003e02280df01b6024c0c4800f0b161aec07285ff03c640ca007c0cb008a009c008915300e2003c02740278046058c0c1818902e600b402280df01260b0c06480a50b62176ca288027031a011c267806d012e092c1414047805a1654262847b02da244c023902e814b032c022839f02c6060c0c481730b2a037c06d8093237a039407a847b014a013a07ac0a5288a4ebc5d440e583c640c206dc04501b6037e039859303a5036e01680db0312388206dc02d0b2a024c06f8e1901b6159481740df805a02946ef40db805a054c02280cb01b638441128db50b2a312481740db878a3852065c093005a10bc1b54093805a032c022859505860af492a80928197165408c818b010501160168595015a011405cc2c301274ef48174045805a1654056807b0572062c04994a5034602e46bf802b0196021c162934900de1f2c9e6852b072601140f28ddf05ea386a065c093294a068c0168595015a0b0c9de902f047212d40bf4093805a1654056809301470b0c9de4093858a031c2ca802d005640bc0f28e1308e211bc6e487591c3d02261de802d058a02240b681a301f60af416192550126163433b8441087204bc0658245008e1cbc22481e6812709bc016818105420984184816881130ef4049802d02da022412980db0ce219b405140db858a031c016816d05c2308c05e865f189102f612084731c9241140ef901e814700d416280c7057a060415082ef0cfa071c05e831f02d249cc14b823f05f1024e162867b0cf20c2c0638089001e094c0f58139050d003e044800f0cf619e40c083d103d5003e162802d057a031c0448253027a0bd404a87e30dd614140b6811b0586024c0728a3d03160e540078236812700b404482c5057a031c129813d05ea02543f186eb0a0a024c1ca9255060e108c0c583e3046d02564ea93ff1521024e0448253058a0bd401682bd02da0ac40868093012a360c91791ff11fa1eba04ac2c5018e0b844e1867d03ca062407a4093858a04f4817825d03aa084c05290fc811300b415e82c302da0b140658e4f0112024c04a80a3057202b4158818b048a0e4c295856303a6076c165826481470b1406380cb086e393c1ca925522aa4754281822f027a0bd43408307031608dc1f184db0846)))) (q (q (ReplayFast.packedGroup 6 0x2041598003007a00ec01c80bb030e47747564029830a19c43194025802a001404182b906a60acc44f8306802b0af401682c301060ae492a93bd060d004e0f48180800f00a4009800705ee0ae2003c2f7085e001c05d82c5002600a40568143080e073401f4007885e004c01480ad002a004c01480ad004a07b42178409000d00960098029015a10bc20483fb02860e2401282c311aa001a012c42f002600a405680158162008c8ee80450346058c0124013802600a400a83a5006a14dc0004015a216004e00981a3045a0052009c1a3050a00a417b8012806b10bc00940298bf204c400ac001085d00260148dbc8007000c1e681808007000c016808d0007000c17e81ef001242b41738e40801352cc0d1821d02ea050c66440038082000c004811705ce0ec48504009801205a401a830880132f741738d70800701240208169005e0154239804d0346121c2429219087e07b43f6809f0006005438c800921e64a1c02583311c95012e173902103be411a00ac05508e605a400a804a80ab396417390bc8097012c1738e571bfe370405f81b4809742ec8108e971e2a08040da4015802a37d2024c04102d200d401781232232056c08b8bdd061219f2020c041072a0a8c025812322320124a0e82c7076e0072025c041072a00bc238804b009b014c0634041805e010471d815b0096014c02680c680a70b14081404b8ce6121a020c041001245b2020c041283a15740d8919d080e012c163840d009b19cc199404ba83a03aca594041885e0a8c0a181cd296500be6418c811eca00dc0c580411ed6012c7b0916d24ae52cc0048dd90346081c6ee802f283a3d5a025cf65006e062c02583b11bb1012e0168f65009600da020cf65006e062c1dc836905ce3d5c7b08a231bb100de7b2804d1ed6014c0208dd907a60f347ab8f610a9a01547a0803700ae3dc422481f303c211bc7a592231ee5015e7b28053008237641e98f5700aa3d0401b804d1ed60f347b0854d00ae3b9c22581f308de19b47b9405780aa3d040208dd9009a3dac01d802d24ee07847a540558082376402a808f1ee1015602a800500ae3b9c0ae8f3280af013402a8f6500a601046ec83cd25c2015c144854680af3d940208dd900a60f4c31081ea80ab01040168dd8808301d41b6804d1ed601040f28f40808301347b58f6500ea010444f80ac80a710bc7b2404d9eca09647b2842f1bb204b47b283cb1ec20014162804d1ee219ac7b9848708de031a026cf6507a204147ab40419bb20b9c6ec818b1e660db402080e11cdd01060208dd9190207940f18f411e963d4403988a6801b003401c826c808f07644bc404582e210240e881c3063a06cc202402b8bc247740d5802b0bce063c4fe402b8bce25ea012c025033a031a012c0c7004a071c2038409076e066401591dd032500ae0638025186e307c18890a5201a3a441008964804b0bdc056401d818e07dc0104001804a000400e818b02620ae200ec04d024e00943398045003a000403e8047035a00ac06383110bce38da023c045016a00940268673000200ae023802b00020094026867301ae0114029855d03da16742c382db04b607c412e4053804a00040b580e6808f00940a181dd080e05ac114402b808e00aa026c3bd00fa000400e8025008a013415c80ad080e102402a805307f62f2c5e48e3303ae03a202ac25d00f5014e05682b903da328c18d8323025601f40e783bd00a61e647234053815a0ae40f68df704e611340fe89a0809b01140128001009a014c0568407081201540f6805704b609740a380a080af0094000805300f50156012800100a6011402a807a80a701340228025003a00040a1867300a603ac084805505a2039c0a5813b08120fec15b88d500b9015612d825d19be0282029c04500a6436412e4053804a013400080ef03da0172026c045004a000401582b9009a5074024872d04ba014a026c02500020ae4015855d0b3a161c022805304b6097466f804c80a700940008058808f035c057946b09f50116048814305d200740228103076e008433c81f6808b009400e800102860ae4056818b080e0bb401fc103076e1032012c01d008a0094000804725c23434046804b07b20dfc0a18177041a014c86c826d04ae00fa029c1810fee094408180c304b647747574047803a012c0984045834600740234025803a0094025804504ba0074029804b00d9014e00e802525c23a040258045018e014c000867121b247742ee4053803a012c0c0404586ba060201fc41120bd00960128045007e000400e804b011a49dc04287a10702092c031823b00da031c16881f925d50096022803f003a0094025808d24ee1e841c0887b037e1052022c001003a009402583d9008901464728aa6808b0074046402580960114012404b83160232022c3d50119009602280250096092c231858706760492025c1a7055612fc023c223011901160a1855906c6105c0d387a300ca092c2cd81b902e9009611d80d8803b000400e80250316011c1ec80451469011e051801c804b007400080252172028c07780ac804b0074051801d00020094023802d015a157c3e2859d0526092a023c001024e00b40564025858a096c01680e6803b00b400e8131003a0004012818b01dd00960c58673004a121c16280c70aba16742c3867b27420bcc2378332804b) (ReplayFast.packedGroup 6 0xc05d81c9000602ec12182bb05820b140038299000a0024095814b006e048c0d783cd046a0a5409a818f13d9002600182c50176090c16080170256001c14c80050026002411592dd0bb60042004c00300260b1405d82430582005c0038299000a0aec4cc800904fe06040bf822b25ba0f5c25a85db1276401c08082391d2a3a1c0f08e828013005c0098003058a0b0405d8243000e0a640028079025608ac96e85db02020022009c003002e0b1405d800705320014121801301fe033403c80cf031e05f2009c00301aa001c04385fb058a02ec12182c1002e04ac14c80050576004c78b806900320eec16780a91b2a057c72d40199b5e057c75140138006001c04385fb058a02ec12182c1002e04ac14c800500420eec16780a9003a09fc009801901f5008675381571d45007672e81571cb500660018007058a02ec12182c1002e04ac14c8005079a0b5200bc003000e02ec13c801724320b1c33683c50411005e0018439017609e40cf82c1000e090c162814d116e0afc336827680233be40698f18800700740088003035e009400b8053058a12cc25e805b03f60abc16082dd000e00641e9872705a219b422d40118022000c162819110ee0cdc015802100050096001820d066e0074010c05b062e01da00ec0030176068c0298011031e005c162801d029627b409a802e803b0aec00140178022068c00180530f16005a008c0030576007400182c5034600443c580210522042409580530e86052c17d8ee2803b068c00880210522042400e8621158a2a2437c8a988033068c1e6910a8023000c02983b70022058c0d18003058a0aec0a58019079a0a5200cc003058a068c0a5801102c604cc0294011835e000e0c881a30006004400c89fd13de4ffc3f386ef065a0d1c00dc2ff12ae0a444f540198346000c00880c70322006c0128aab0426006401387df29460ad454094250052007a013c0190036000c0128aab0346004425984bd0e120a2c16181208033006c0128aab09ca000c0d180110426064455685e7018e12cc25e8027008600c401687df0fc6439c37593f70eba16c4310823108be0dd407c80dd003100b600180270086006c0c8802503460044109802d018d00c600180270086068c008801b004a084c0c880c70e0e438c016d4a30053213400040278036009455581910346000c06380270e0e1c4487187d92946312c15a8a80804f006c00181a3004a2aac0c88aad018e03142f38c4b09be1f3406e90e30ee6207c0d040258322006c55685e70346000c00880c705222a040148027005a007c01284de805b06240c08191155a179c25984bd0b6a18dc12f845b15c60974837402783120374013821a804b00a40c48191000612cc38390e3057a0092014c01b0322000c0d180c700521c1c87182bd294500a614881890036068c0018011096612f409085b50c6e296c0bd845e8037006c15e800280370c0c0ca81910e621d8c42a87490e96438c38493ff158600a45479405003e006c003402983220c0c0ca87630e92438c9ff874b00062fcc148801f182a2b5a013c2911502082c12783750502296c3ba801f014e196200dc18b101d004e1a980048007068c25984bd003600b40188007000601c40a4829b23e6454c213845f27ba14ac29a83c50cee009c1974003803600b40188003000e00a4009818b02c600d40994013800e272c0094003834612cc25e80f10072116c33b8002806300b400d81a3096612f4a5983c701c500b600d8029034600c401e813b007600b2018c0310066010400d82b30052068c0038489005a4fd414491530b32232a020c01b0052068c089811f0222052401e80070082058c0c58315026501060d1801b022604440a484bd030219c433d8267008100f60338084806700c400d802903461224019828d05a900ce0d180448063006c01481a3006600c4095803d05aa011688583cd0cee060201ec0310066006c15981a3027601c495f91530a6e14ac2cc8641031206041e69295119500c60198029096600f40798187008a0b540038677041600c2022c01b00ce0034042403d8066006c1598029034606443b8945523e6454c8ea83a701a214dc295864103124d449d5912f03021fa41e6824b05e100ce00d81a3006600f43b891f322a645541d385370b3219f40b180418002004a01ec01b0052068c25984bd01e604a40c382df007a0b5407b910b24ae0f3403380b7002500f60d184bd029600c40cb80008067006c159802903464774095802d027601c495f915300be14ac2cc81c1177d00b60d184bf05aa442c92b80f1079a019c00987a30555006e01681a3018e006c01e8032807f19c42ee403d82c60a52016c1a3003600b40a540398346017a018c1a3133900b615681a3018e00c423781a3018e3edc0b18b90803700a40d180c70066058c00d802d02960ab40b08098805b00b4019818b02c600e200dd1dd0066058c016818b003600e6014803582b200da00dc1a3096604ec61f8e8100360302019c1a3018e0604338867b030a017c15c402d8052068c05a4029800a00a41058006805300a44b6818912f206444bd8179269e2592014c189032225ec4b6924512f1009601982c502a60bd409e8095039a013200ac02100a20b5c09a873110b22a72009c015002600940168615005204241aa801c805b0054259800707b2)) (q (ReplayFast.packedGroup 4 0x53c001806f02fe007433d8671015a003c06b890b042d003e001814b09120a9414f877108a60272005c07100160454076814e8017000c038815502ee00bc21783c502fe006400e86770016003c8f9899d0385003e001801902e20554104847b07fa0092005c00300e205540bb842f07960064005923f0042008c04b91be8003000c0008029001200b40038212800300040148009009e004c00f806b044e060c0438219028613442178cb5018e04747e8800f04b6022c110847f244a3efc75d846b08d20024109801b083e05bc39284b10e961c441a58881132d007e0018029000e00c2009c9fd000200a4004806b044e060c043814309a210bc6588cb5018e04747e8800f0a06096c045822108fe17849128fbf1d76107c234878713e6004c4fd40018052002400081ad005e00c412980870056007a018cad713fa216c561402f8006001e1118006800300a4004802d0002084a016c01b21b900060018223001225b403f808d077a00042fc8de6805712440634029800605140c4817e804f098c050402582aa1f7200dc3030035008e0aa871c801b026c006402182aa0d6200ec023193900661628324802f179c2df886b05921f42009c5bf222d00462df84e107d60c1469787d119ce1f642f086ef04d20014007825b048e27f4196826a8013) (q (ReplayFast.packedGroup 3 0x148ee819b02aa01ac007400d859604f487e800e801700a400481ad02f2011c87e896c8003000400b8003003200bc002800b02aa05dc21783cd001a05fc0358029001200541cf858d0882053c0094015802a01e46e1401780060004005815502fe002433893490395003e5558aad002e2a8a006c003001605540bf8009001a493c01f80c6801b000c0aa806b003a05dc017842f00320014005800d001e17ec1e682f0801b002400683cd0025003601485db0012493c0638061054e11c4795400b8032002c006835a8017006401780050012002c009c25d2235003e0b88026801705540b88019005e002c190811501da) (ReplayFast.packedGroup 2 0x1200a400080050032000c09e806b0286084c000800500320024001813d00d6050c11b8029032a00444fd400380060014004802900321a94003800c800b00a4004800b23ba00140cd815521b22aac0358a5b04f62ab2002c0290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33460 : (runProg 6 (evenMask 217) (s33460,get4 s33460 0) p33460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h20 h39 h44 h56 h64 h72 h79 h80 h84 h92 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u20 (R u8 Z1220 8) 20) 56)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,Z7525,(R u1 Z3 1)⟩,⟨Z1114,Z5093,Z1114,Z1114⟩,⟨Z1957,Z6102,Z1957,Z1957⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z6806 u24 24),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z176,(R (R Z4232 u15 15) u79 79),(R Z7743 u40 40),Z176⟩,⟨Z1343,(R (R Z5236 u15 15) u79 79),Z1343,Z1343⟩,⟨(R Z2236 u108 108),(R Z6290 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6951 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z475,Z4564,Z475,Z475⟩,⟨(R u29 Z1502 29),Z5472,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),(R Z6454 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3427,Z7213,Z3427,Z3427⟩⟩,⟨⟨Z695,Z4955,Z695,Z695⟩,⟨Z1750,Z5742,Z1750,Z1750⟩,⟨(R u113 Z2602 113),(R Z6688 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3729,(R Z7409 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4124 u15 15) u79 79),(R Z7556 u64 64),(R u65 Z31 65)⟩,⟨Z1143,Z5132,Z1143,Z1143⟩,⟨(R u39 Z1996 39),Z6156,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,(R (R Z6828 u24 24) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z247,Z4332,(R Z7786 u64 64),Z247⟩,⟨(R u92 Z1390 92),(R (R Z5258 u15 15) u79 79),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6328 u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3208,Z7044,Z3208,Z3208⟩⟩,⟨⟨Z503,Z4649,Z503,Z503⟩,⟨(R u93 Z1534 93),Z5550,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6490 u24 24) u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3512,(R (R Z7295 u24 24) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u8 Z797 8),Z4984,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1801,Z5954,Z1801,Z1801⟩,⟨(R u49 Z2682 49),(R Z6730 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3771,(R (R Z7430 u24 24) u80 80),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4170,Z7618,(R u65 Z66 65)⟩,⟨Z1182,Z5163,Z1182,Z1182⟩,⟨(R u109 Z2122 109),Z6212,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2997,(R (R Z6862 u40 40) u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z296 u72 72),Z4442,(R Z7845 u64 64),(R Z296 u72 72)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5283 u15 15) u79 79),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2320 109),Z6362,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3294,(R Z7087 u40 40),Z3294,Z3294⟩⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨(R Z1604 u79 79),Z5618,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2517 113),(R Z6572 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7319 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R Z933 u84 84),Z5014,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R u56 Z2749 56),(R Z6763 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3855,(R (R Z7462 u40 40) u80 80),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4206 u15 15) u79 79),(R (R Z7663 u24 24) u40 40),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R (R Z5215 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),(R Z6246 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),Z6897,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u8 Z364 8),Z4520,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u93 Z1486 93),Z5434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z6404 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R Z7169 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u44 Z583 44),Z4919,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1659,Z5678,Z1659,Z1659⟩,⟨(R u113 Z2553 113),(R Z6624 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,(R Z7369 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z993 20),Z5049,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1870 u108 108),Z6030,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,(R Z6783 u80 80),Z2787,Z2787⟩,⟨Z3883,(R Z7489 u24 24),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4095,Z7533,(R u65 Z19 65)⟩,⟨Z1122,Z5101,Z1122,Z1122⟩,⟨Z1963,Z6118,Z1963,Z1963⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),Z6813,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4236 u15 15) u79 79),Z7755,(R (R Z190 u72 72) u84 84)⟩,⟨(R u92 Z1347 92),(R (R Z5241 u15 15) u79 79),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2240 u108 108),(R Z6298 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6974 u24 24) u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z483,Z4587,Z483,Z483⟩,⟨(R u29 Z1506 29),Z5479,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R (R Z6462 u24 24) u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3452,(R Z7232 u24 24),Z3452,Z3452⟩⟩,⟨⟨(R Z720 u80 80),Z4960,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1756,Z5768,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3735,(R (R Z7415 u40 40) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4136,(R Z7565 u64 64),(R u1 Z37 1)⟩,⟨Z1147,Z5139,Z1147,Z1147⟩,⟨(R (R u39 Z2002 39) u40 40),Z6170,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R Z2967 u60 60),Z6843,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u8 Z262 8),Z4344,Z7794,(R u8 Z262 8)⟩,⟨(R u92 Z1394 92),(R (R Z5263 u15 15) u79 79),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2297 45),(R Z6336 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3234 u64 64),Z7066,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z507,Z4655,Z507,Z507⟩,⟨(R u29 Z1554 29),Z5576,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R Z6540 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R Z7301 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4990,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),Z5966,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),(R Z6736 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3827,(R Z7444 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4184,Z7624,(R u65 Z70 65)⟩,⟨Z1196,Z5176,Z1196,Z1196⟩,⟨(R u44 Z2150 44),Z6220,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3020 u60 60),Z6872,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z300,Z4452,(R Z7851 u64 64),Z300⟩,⟨(R u29 Z1468 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z6370 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3302 124),Z7101,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4732,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5632,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u49 Z2523 49),Z6584,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,Z7330,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z944 20),Z5022,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1848,Z6006,Z1848,Z1848⟩,⟨Z2769,(R Z6767 u24 24),Z2769,Z2769⟩,⟨Z3866,(R (R Z7466 u40 40) u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4212 u15 15) u79 79),(R (R Z7677 u24 24) u64 64),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2191 44),Z6258,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3079 124),Z6923,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4529,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z6416,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3331,(R Z7188 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4924 u15 15) u79 79),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5710,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6662,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3672,Z7386,Z3672,Z3672⟩⟩,⟨⟨(R (R (R u20 Z1014 20) u24 24) u28 28),(R (R Z5059 u15 15) u79 79),(R (R (R u20 Z1014 20) u24 24) u28 28),(R (R (R u20 Z1014 20) u24 24) u28 28)⟩,⟨(R Z1920 u103 103),Z6050,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2796 56),(R Z6788 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3946,Z7498,Z3946,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R Z7541 u40 40),(R u65 Z23 65)⟩,⟨Z1133,Z5116,Z1133,Z1133⟩,⟨Z1969,Z6136,Z1969,Z1969⟩,⟨(R u49 Z2907 49),(R Z6819 u24 24),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4250 u15 15) u79 79),(R Z7767 u64 64),(R u1 Z195 1)⟩,⟨Z1358,(R (R Z5247 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u44 Z2246 44),(R Z6309 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3181 u64 64),(R Z7008 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z491,Z4600,Z491,Z491⟩,⟨(R u29 Z1510 29),Z5494,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u44 Z2448 44),(R Z6474 u24 24),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩,⟨⟨Z789,Z4969,Z789,Z789⟩,⟨Z1762,Z5797,Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R Z6710 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,(R Z7420 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4148,(R Z7573 u24 24),(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),Z5146,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6182,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z6848 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z282,Z4368,(R Z7810 u40 40),Z282⟩,⟨Z1412,(R (R Z5270 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R (R Z6345 u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3246,(R (R Z7074 u40 40) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z511,Z4670,Z511,Z511⟩,⟨(R u29 Z1566 29),Z5599,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,(R Z7305 u80 80),Z3536,Z3536⟩⟩,⟨⟨Z883,Z5000,Z883,Z883⟩,⟨(R u44 Z1820 44),Z5974,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2734,Z6748,Z2734,Z2734⟩,⟨Z3842,(R Z7450 u80 80),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4194 u15 15) u79 79),(R Z7646 u24 24),(R u1 Z91 1)⟩,⟨Z1200,Z5185,Z1200,Z1200⟩,⟨Z2170,Z6228,Z2170,Z2170⟩,⟨(R Z3024 u60 60),(R Z6877 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4470,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1473 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6382,Z2329,Z2329⟩,⟨(R Z3314 u120 120),(R (R Z7117 u24 24) u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z564 u79 79),Z4908,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u92 Z1637 92),Z5642,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2528 49),(R Z6598 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,(R (R Z7342 u24 24) u64 64),Z3618,Z3618⟩⟩,⟨⟨Z979,Z5028,Z979,Z979⟩,⟨Z1856,Z6014,Z1856,Z1856⟩,⟨Z2779,Z6773,Z2779,Z2779⟩,⟨Z3875,(R (R Z7478 u64 64) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4218 u15 15) u79 79),(R (R Z7686 u24 24) u64 64),(R u65 Z129 65)⟩,⟨Z1317,(R (R Z5225 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u44 Z2198 44),Z6274,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z6932 u80 80),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),Z5454,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z6428,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3341,(R Z7197 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4928 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5720,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6670 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3679,(R Z7396 u64 64),Z3679,Z3679⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5063 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u40 40),(R Z6072 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2828,(R Z6794 u24 24),Z2828,Z2828⟩,⟨(R (R Z4055 u15 15) u79 79),(R (R Z7504 u24 24) u40 40),(R (R Z4055 u15 15) u79 79),(R (R Z4055 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R (R Z7545 u40 40) u64 64),(R u65 Z27 65)⟩,⟨Z1137,Z5122,Z1137,Z1137⟩,⟨Z1974,Z6148,Z1974,Z1974⟩,⟨(R u113 Z2933 113),(R Z6824 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R (R Z7775 u40 40) u64 64),(R u65 Z232 65)⟩,⟨(R Z1382 u28 28),(R (R Z5252 u15 15) u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 Z2253 44),(R Z6316 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3202,Z7029,Z3202,Z3202⟩⟩,⟨⟨Z498,Z4615,Z498,Z498⟩,⟨(R u93 Z1530 93),Z5526,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u108 108),(R Z6482 u24 24),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3498,(R Z7286 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z793,Z4978,Z793,Z793⟩,⟨(R u39 Z1784 39),Z5816,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u124 Z2662 124),(R Z6719 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3763,(R (R Z7425 u24 24) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4156,Z7591,(R u65 Z62 65)⟩,⟨Z1178,Z5156,Z1178,Z1178⟩,⟨(R u109 Z2110 109),Z6196,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),Z6853,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z292,Z4418,Z7835,Z292⟩,⟨(R u92 Z1445 92),(R (R Z5276 u15 15) u79 79),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,(R Z7080 u80 80),Z3261,Z3261⟩⟩,⟨⟨Z536,Z4688,Z536,Z536⟩,⟨(R u93 Z1583 93),Z5606,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z6562,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7311,Z3564,Z3564⟩⟩,⟨⟨Z927,Z5006,Z927,Z927⟩,⟨(R u44 Z1827 44),(R Z5982 u24 24),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2745 56),(R Z6756 u40 40),(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3849,(R Z7455 u80 80),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4200 u15 15) u79 79),(R Z7658 u24 24),(R u1 Z101 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5210 u15 15) u79 79),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2182,(R Z6236 u80 80),Z2182,Z2182⟩,⟨(R u124 Z3030 124),(R Z6883 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4512,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1477 29),Z5429,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6396,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,(R (R Z7151 u40 40) u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u44 Z572 44),Z4912,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u92 Z1645 92),Z5656,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2549 113),(R Z6610 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,(R Z7362 u40 40),Z3633,Z3633⟩⟩,⟨⟨(R Z985 u84 84),Z5041,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1865 u108 108),Z6022,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2783 u120 120),(R Z6778 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3879,(R Z7484 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z4227 u15 15) u79 79),Z7737,(R u20 (R u8 Z158 8) 20)⟩,⟨(R Z1330 u28 28),(R (R Z5230 u15 15) u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2229,Z6282,Z2229,Z2229⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z6942 u80 80),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z459,Z4551,Z459,Z459⟩,⟨(R u93 Z1498 93),Z5459,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),Z6438,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3412,(R (R Z7201 u64 64) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z682,(R (R Z4935 u15 15) u79 79),Z682,Z682⟩,⟨Z1735,Z5733,Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6678,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3686,(R Z7402 u80 80),Z3686,Z3686⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5068 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u40 40),Z6084,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6801,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z4070,(R Z7509 u24 24),Z4070,Z4070⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,Z7526,(R u1 Z5 1)⟩,⟨(R Z1118 u24 24),Z5095,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1960,Z6106,Z1960,Z1960⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6809,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z182,(R (R Z4233 u15 15) u79 79),(R Z7745 u40 40),Z182⟩,⟨(R u92 Z1344 92),(R (R Z5237 u15 15) u79 79),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2237 u108 108),(R Z6292 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6954,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z476,Z4566,Z476,Z476⟩,⟨(R u29 Z1503 29),Z5474,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6456 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3430,(R Z7215 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z696,Z4956,Z696,Z696⟩,⟨Z1751,Z5745,Z1751,Z1751⟩,⟨(R u113 Z2603 113),Z6690,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3730,(R (R Z7410 u64 64) u80 80),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,Z7558,(R u65 Z32 65)⟩,⟨Z1144,Z5133,Z1144,Z1144⟩,⟨(R (R u39 Z1998 39) u40 40),Z6158,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2953,Z6839,Z2953,Z2953⟩⟩,⟨⟨(R u8 Z249 8),Z4334,Z7789,(R u8 Z249 8)⟩,⟨(R u92 Z1391 92),(R (R Z5259 u15 15) u79 79),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6330 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3209,Z7049,Z3209,Z3209⟩⟩,⟨⟨Z504,Z4651,Z504,Z504⟩,⟨(R u93 Z1535 93),Z5554,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6492 u24 24) u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3517,(R Z7297 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4985,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1811,Z5958,Z1811,Z1811⟩,⟨(R u49 Z2688 49),Z6732,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3773,(R (R Z7431 u24 24) u80 80),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4172,Z7620,(R u65 Z67 65)⟩,⟨Z1183,Z5164,Z1183,Z1183⟩,⟨Z2133,Z6214,Z2133,Z2133⟩,⟨Z2999,Z6869,Z2999,Z2999⟩⟩,⟨⟨(R Z297 u72 72),Z4444,Z7846,(R Z297 u72 72)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5284 u15 15) u79 79),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2321 109),Z6364,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3296 124),Z7089,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z554,Z4706,Z554,Z554⟩,⟨Z1606,Z5619,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6578,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,Z7323,Z3589,Z3589⟩⟩,⟨⟨Z934,Z5015,Z934,Z934⟩,⟨(R u44 Z1838 44),Z5996,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2750 56),(R Z6764 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3856,(R (R Z7463 u40 40) u80 80),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4208 u15 15) u79 79),(R (R (R Z7666 u24 24) u40 40) u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R Z6248 u24 24),Z2187,Z2187⟩,⟨(R u124 Z3035 124),(R Z6902 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z4526,(R (R u8 Z374 8) u24 24),(R (R u8 Z374 8) u24 24)⟩,⟨(R u93 Z1487 93),Z5437,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6410,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3326,(R Z7173 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z586 u28 28),Z4920,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5692,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6654,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,(R Z7375 u40 40),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z999 20),Z5050,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6042 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6784 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,⟨Z3884,Z7492,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,Z7537,(R u65 Z20 65)⟩,⟨Z1124,Z5103,Z1124,Z1124⟩,⟨Z1966,(R Z6122 u24 24),Z1966,Z1966⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z6815,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4246 u15 15) u79 79),(R Z7758 u64 64),(R Z191 u84 84)⟩,⟨(R u92 Z1348 92),(R (R Z5242 u15 15) u79 79),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2241,(R Z6300 u80 80),Z2241,Z2241⟩,⟨Z3158,(R (R Z6981 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z485,Z4588,Z485,Z485⟩,⟨(R u29 Z1507 29),Z5480,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R (R Z6464 u24 24) u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3454,(R Z7234 u24 24),Z3454,Z3454⟩⟩,⟨⟨(R Z721 u80 80),Z4961,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1759,Z5772,Z1759,Z1759⟩,⟨(R u113 Z2613 113),(R Z6700 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3738,(R Z7417 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4138,(R Z7568 u24 24),(R u1 Z39 1)⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨Z2067,(R Z6174 u80 80),Z2067,Z2067⟩,⟨(R Z2968 u60 60),Z6844,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u8 Z263 8),Z4350,(R Z7796 u64 64),(R u8 Z263 8)⟩,⟨(R u92 Z1395 92),(R (R Z5266 u15 15) u79 79),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2299 45),(R Z6340 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3235 u64 64),(R Z7068 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z508,Z4656,Z508,Z508⟩,⟨(R u29 Z1555 29),Z5580,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3530,(R Z7302 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4991,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z6742,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3829,(R (R Z7445 u40 40) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4186,Z7625,(R u65 Z71 65)⟩,⟨Z1197,Z5177,Z1197,Z1197⟩,⟨(R u44 Z2151 44),Z6222,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3021 u60 60),(R Z6873 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4462,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u29 Z1470 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R Z6372 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3303 124),(R (R Z7110 u24 24) u40 40),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4904 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5636,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z6586,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,(R Z7331 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z953,Z5023,Z953,Z953⟩,⟨Z1850,Z6008,Z1850,Z1850⟩,⟨Z2770,Z6769,Z2770,Z2770⟩,⟨Z3868,(R (R (R Z7467 u40 40) u64 64) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4214 u15 15) u79 79),(R Z7680 u24 24),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2194 44),Z6260,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3080 124),(R Z6924 u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4531,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),Z5445,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),(R Z6418 u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,(R (R Z7190 u24 24) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4925 u15 15) u79 79),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5716,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6664,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3674,(R Z7387 u64 64),Z3674,Z3674⟩⟩,⟨⟨(R (R (R u20 Z1015 20) u24 24) u28 28),(R (R Z5060 u15 15) u79 79),(R (R (R u20 Z1015 20) u24 24) u28 28),(R (R (R u20 Z1015 20) u24 24) u28 28)⟩,⟨Z1924,(R Z6054 u24 24),Z1924,Z1924⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6789 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,⟨Z4050,(R Z7500 u64 64),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R Z7542 u40 40),(R u65 Z24 65)⟩,⟨Z1134,Z5117,Z1134,Z1134⟩,⟨Z1971,(R Z6138 u40 40),Z1971,Z1971⟩,⟨(R u113 Z2921 113),(R Z6820 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4251 u15 15) u79 79),(R Z7770 u40 40),(R u1 Z206 1)⟩,⟨Z1360,(R (R Z5248 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u44 Z2247 44),(R Z6310 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3182 u64 64),(R (R Z7015 u40 40) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z492,Z4602,Z492,Z492⟩,⟨(R u93 Z1527 93),Z5498,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6476 u24 24),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3489,Z7281,Z3489,Z3489⟩⟩,⟨⟨Z790,Z4972,Z790,Z790⟩,⟨Z1763,Z5800,Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,(R Z7421 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4150,(R Z7574 u24 24),(R u1 Z43 1)⟩,⟨(R Z1173 u24 24),Z5147,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6186 u24 24),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),Z6850,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z283,Z4378,(R (R Z7811 u40 40) u64 64),Z283⟩,⟨(R u92 Z1440 92),(R (R Z5271 u15 15) u79 79),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2313 109),(R (R Z6346 u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3258,(R Z7076 u80 80),Z3258,Z3258⟩⟩,⟨⟨Z512,Z4671,Z512,Z512⟩,⟨(R u29 Z1568 29),Z5601,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z6554,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,(R (R Z7306 u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R u20 Z894 20),Z5002,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1821,Z5976,Z1821,Z1821⟩,⟨(R u56 Z2736 56),(R Z6749 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3843,(R Z7451 u80 80),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4196 u15 15) u79 79),(R (R Z7651 u24 24) u64 64),(R u1 Z92 1)⟩,⟨Z1229,Z5192,Z1229,Z1229⟩,⟨Z2171,(R Z6232 u64 64),Z2171,Z2171⟩,⟨(R u124 Z3026 124),Z6879,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4486,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6386,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨Z565,Z4909,Z565,Z565⟩,⟨(R u92 Z1639 92),Z5645,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3619,Z7353,Z3619,Z3619⟩⟩,⟨⟨Z980,Z5036,Z980,Z980⟩,⟨Z1857,Z6016,Z1857,Z1857⟩,⟨Z2780,Z6774,Z2780,Z2780⟩,⟨Z3876,(R Z7479 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4219 u15 15) u79 79),(R (R Z7687 u24 24) u64 64),(R u65 Z130 65)⟩,⟨Z1327,(R (R Z5226 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u44 Z2199 44),Z6276,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z6934 u24 24) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4546,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),Z5455,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),Z6430,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3393,(R Z7198 u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4930 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R Z6672 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3680,(R Z7397 u64 64),Z3680,Z3680⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5064 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1947 u40 40),Z6078,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2831,Z6797,Z2831,Z2831⟩,⟨(R (R Z4056 u15 15) u79 79),(R Z7506 u24 24),(R (R Z4056 u15 15) u79 79),(R (R Z4056 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,Z7552,(R u65 Z28 65)⟩,⟨Z1138,Z5125,Z1138,Z1138⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z6825 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4320,Z7782,(R u65 Z233 65)⟩,⟨(R Z1383 u28 28),(R (R Z5253 u15 15) u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2255 44),(R (R Z6318 u40 40) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3205,(R Z7030 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z500,Z4616,Z500,Z500⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6484 u24 24),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3500,(R Z7291 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u8 Z794 8),Z4980,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1789,Z5841,Z1789,Z1789⟩,⟨(R u124 Z2668 124),Z6725,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3764,(R (R (R Z7426 u24 24) u40 40) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4162,Z7592,(R u65 Z63 65)⟩,⟨Z1179,Z5158,Z1179,Z1179⟩,⟨(R u109 Z2115 109),Z6200,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),(R Z6855 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z293,Z4426,(R Z7841 u64 64),Z293⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z5278 u15 15) u79 79),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u109 Z2317 109),Z6352,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,(R (R Z7081 u64 64) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z537 u15 15),Z4691,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1590 93),Z5607,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6564,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R Z7312 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R Z930 u84 84),Z5007,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1828,(R Z5984 u24 24),Z1828,Z1828⟩,⟨(R u56 Z2746 56),Z6758,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3850,(R Z7456 u80 80),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4202 u15 15) u79 79),(R (R Z7659 u24 24) u64 64),(R u1 Z102 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5211 u15 15) u79 79),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R Z2183 u108 108),Z6238,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),Z6884,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u8 Z354 8),Z4516,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1483 29),Z5430,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),(R Z6398 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,Z7158,Z3321,Z3321⟩⟩,⟨⟨(R u44 Z574 44),Z4914,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1647,Z5658,Z1647,Z1647⟩,⟨(R u113 Z2550 113),(R Z6612 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,Z7364,Z3637,Z3637⟩⟩,⟨⟨(R Z986 u84 84),Z5042,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1866 u108 108),Z6024,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2784 u120 120),(R Z6779 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3880,(R (R Z7485 u64 64) u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4228 u15 15) u79 79),Z7739,(R u8 Z159 8)⟩,⟨(R Z1333 u28 28),(R (R Z5233 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z6944 u80 80),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z465,Z4552,Z465,Z465⟩,⟨(R u93 Z1499 93),Z5462,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6440,Z2382,Z2382⟩,⟨Z3417,(R Z7203 u24 24),Z3417,Z3417⟩⟩,⟨⟨Z692,(R (R Z4936 u15 15) u79 79),Z692,Z692⟩,⟨Z1736,Z5736,Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3688,(R (R Z7403 u40 40) u80 80),Z3688,Z3688⟩⟩,⟨⟨Z1091,(R (R Z5071 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1951,Z6086,Z1951,Z1951⟩,⟨(R (R Z2837 u103 103) u120 120),Z6803,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z4074,(R Z7510 u24 24),Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R Z7530 u64 64),(R u1 Z11 1)⟩,⟨(R Z1119 u24 24),Z5096,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1961,(R Z6110 u80 80),Z1961,Z1961⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R Z6810 u40 40),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4234 u15 15) u79 79),(R (R Z7747 u40 40) u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨(R u92 Z1345 92),(R (R Z5238 u15 15) u79 79),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2238 u108 108),(R Z6294 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6959 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z478,Z4568,Z478,Z478⟩,⟨(R u29 Z1504 29),Z5475,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R Z6458 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3434,Z7224,Z3434,Z3434⟩⟩,⟨⟨(R Z718 u80 80),Z4957,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1752,Z5752,Z1752,Z1752⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3732,(R (R Z7411 u24 24) u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4132,Z7559,(R u65 Z34 65)⟩,⟨Z1145,Z5137,Z1145,Z1145⟩,⟨(R (R u39 Z2000 39) u40 40),Z6162,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2964,(R Z6840 u40 40),Z2964,Z2964⟩⟩,⟨⟨(R u8 Z258 8),Z4336,(R Z7790 u64 64),(R u8 Z258 8)⟩,⟨(R u92 Z1392 92),(R (R Z5261 u15 15) u79 79),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6332 u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3211,Z7059,Z3211,Z3211⟩⟩,⟨⟨Z505,Z4652,Z505,Z505⟩,⟨(R u93 Z1536 93),Z5558,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z6534,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3521,(R Z7298 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4986,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),Z5962,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),Z6734,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3823,(R (R Z7432 u24 24) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4182,Z7621,(R u65 Z68 65)⟩,⟨Z1184,Z5172,Z1184,Z1184⟩,⟨Z2136,Z6216,Z2136,Z2136⟩,⟨Z3015,Z6870,Z3015,Z3015⟩⟩,⟨⟨Z298,Z4448,(R Z7848 u64 64),Z298⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5292 u15 15) u79 79),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2322 109),Z6366,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3297 124),(R Z7095 u24 24),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z558,Z4730,Z558,Z558⟩,⟨(R (R Z1627 u24 24) u28 28),Z5623,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2519 113),Z6580,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩,⟨⟨Z936,Z5016,Z936,Z936⟩,⟨Z1845,(R Z5998 u40 40),Z1845,Z1845⟩,⟨Z2754,Z6765,Z2754,Z2754⟩,⟨Z3857,(R (R Z7464 u40 40) u80 80),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4210 u15 15) u79 79),(R Z7673 u24 24),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),Z6254,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,Z6903,Z3044,Z3044⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4527,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨(R u93 Z1488 93),Z5438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6412,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3327,(R Z7180 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z593,(R (R Z4922 u15 15) u79 79),Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5697,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6656,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3647,(R (R Z7376 u40 40) u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z1005 20),Z5056,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1905 109),(R Z6044 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z6785 u40 40) u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,⟨Z3885,(R Z7493 u40 40),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R Z7538 u64 64),(R u65 Z21 65)⟩,⟨Z1125,Z5113,Z1125,Z1125⟩,⟨Z1967,Z6130,Z1967,Z1967⟩,⟨(R u49 Z2895 49),Z6816,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4247 u15 15) u79 79),Z7761,(R (R Z192 u72 72) u84 84)⟩,⟨(R u92 Z1349 92),(R (R Z5245 u15 15) u79 79),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u44 Z2243 44),(R (R Z6302 u24 24) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3175,(R Z7001 u40 40),Z3175,Z3175⟩⟩,⟨⟨Z486,Z4595,Z486,Z486⟩,⟨(R u29 Z1508 29),Z5488,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R Z6470 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3455,(R (R Z7237 u24 24) u64 64),Z3455,Z3455⟩⟩,⟨⟨Z722,Z4964,Z722,Z722⟩,⟨Z1760,Z5773,Z1760,Z1760⟩,⟨(R u113 Z2614 113),(R Z6706 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3741,(R Z7418 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4146,(R (R Z7570 u24 24) u40 40),(R u1 Z40 1)⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6176 u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2970 u60 60),Z6846,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z267,Z4364,(R (R Z7807 u40 40) u64 64),Z267⟩,⟨(R u92 Z1396 92),(R (R Z5267 u15 15) u79 79),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2301 45),(R Z6342 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3237,(R Z7069 u80 80),Z3237,Z3237⟩⟩,⟨⟨Z509,Z4666,Z509,Z509⟩,⟨(R u29 Z1557 29),Z5586,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R Z7303 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4992,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5970 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2726 113),Z6743,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3830,(R Z7447 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,Z4187,(R Z7629 u64 64),Z88⟩,⟨Z1198,Z5178,Z1198,Z1198⟩,⟨(R u44 Z2152 44),Z6224,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3022 u60 60),Z6875,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4464,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1471 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3306,(R Z7112 u24 24),Z3306,Z3306⟩⟩,⟨⟨Z562,Z4906,Z562,Z562⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5637,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z6588,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3616,(R Z7334 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z954,Z5024,Z954,Z954⟩,⟨Z1851,Z6010,Z1851,Z1851⟩,⟨Z2777,Z6770,Z2777,Z2777⟩,⟨Z3873,(R Z7475 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4215 u15 15) u79 79),(R (R Z7681 u24 24) u64 64),(R u65 Z127 65)⟩,⟨Z1304,(R (R Z5223 u15 15) u79 79),Z1304,Z1304⟩,⟨(R u44 Z2196 44),Z6270,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6928,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4532,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),Z5447,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R Z6420 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,(R Z7192 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4926 u15 15) u79 79),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5718,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z6666,Z2574,Z2574⟩,⟨Z3675,Z7390,Z3675,Z3675⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5061 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨(R u39 Z2804 39),(R Z6791 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩,⟨Z4052,(R Z7502 u24 24),Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R Z7543 u40 40),(R u65 Z25 65)⟩,⟨Z1135,Z5118,Z1135,Z1135⟩,⟨Z1972,(R Z6140 u40 40),Z1972,Z1972⟩,⟨(R u113 Z2927 113),(R (R Z6821 u24 24) u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4252 u15 15) u79 79),(R Z7773 u40 40),(R u65 Z221 65)⟩,⟨Z1380,(R (R Z5249 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u44 Z2249 44),(R Z6312 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3183,Z7022,Z3183,Z3183⟩⟩,⟨⟨Z496,Z4603,Z496,Z496⟩,⟨(R u93 Z1528 93),Z5501,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,(R Z6478 u24 24),Z2469,Z2469⟩,⟨Z3493,(R Z7282 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u8 Z791 8),Z4973,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1765,Z5806,Z1765,Z1765⟩,⟨Z2628,Z6713,Z2628,Z2628⟩,⟨Z3761,(R (R Z7422 u64 64) u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R Z7575 u24 24),(R u1 Z44 1)⟩,⟨Z1175,Z5150,Z1175,Z1175⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6188 u24 24),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2983 124),Z6851,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z290,Z4396,(R (R Z7814 u40 40) u64 64),Z290⟩,⟨(R u92 Z1442 92),(R (R Z5272 u15 15) u79 79),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2314 109),(R (R Z6347 u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3259,(R Z7077 u80 80),Z3259,Z3259⟩⟩,⟨⟨Z522,Z4672,Z522,Z522⟩,⟨(R u93 Z1580 93),Z5602,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6556,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,Z7307,Z3543,Z3543⟩⟩,⟨⟨Z908,Z5003,Z908,Z908⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨(R u56 Z2737 56),(R Z6752 u24 24),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3847,(R (R Z7452 u64 64) u80 80),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4198 u15 15) u79 79),(R (R Z7652 u24 24) u40 40),(R u1 Z99 1)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5208 u15 15) u79 79),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2179,(R Z6234 u80 80),Z2179,Z2179⟩,⟨(R u124 Z3028 124),(R Z6880 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4488,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1475 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z6388,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z7129 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z567,Z4910,Z567,Z567⟩,⟨Z1641,Z5652,Z1641,Z1641⟩,⟨(R u49 Z2531 49),(R Z6606 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,Z7360,Z3620,Z3620⟩⟩,⟨⟨(R Z983 u84 84),Z5037,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1860,Z6018,Z1860,Z1860⟩,⟨(R Z2781 u120 120),Z6775,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3877,(R Z7481 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4220 u15 15) u79 79),(R Z7733 u40 40),Z141⟩,⟨(R Z1328 u28 28),(R (R Z5228 u15 15) u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2203,Z6278,Z2203,Z2203⟩,⟨(R u124 Z3089 124),(R (R Z6938 u40 40) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4548,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1496 93),Z5457,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6432,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3395,(R Z7199 u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4931 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,Z5724,Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z6674,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3682,(R Z7398 u80 80),Z3682,Z3682⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5066 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),Z6080,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6798 u40 40),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z4062,(R Z7507 u24 24),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4122 u15 15) u79 79),Z7554,(R u65 Z29 65)⟩,⟨Z1140,Z5126,Z1140,Z1140⟩,⟨Z1976,Z6152,Z1976,Z1976⟩,⟨(R u113 Z2939 113),(R Z6826 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4327,Z7783,(R u65 Z239 65)⟩,⟨(R u92 Z1388 92),(R (R Z5256 u15 15) u79 79),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u44 Z2260 44),(R (R Z6320 u40 40) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3206,Z7032,Z3206,Z3206⟩⟩,⟨⟨Z501,Z4619,Z501,Z501⟩,⟨(R u93 Z1532 93),Z5537,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6486 u24 24),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3503,(R Z7293 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u8 Z795 8),Z4981,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1799,Z5842,Z1799,Z1799⟩,⟨(R (R Z2677 u84 84) u120 120),Z6726,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3765,(R (R Z7428 u24 24) u80 80),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,Z7599,(R u65 Z64 65)⟩,⟨Z1180,Z5159,Z1180,Z1180⟩,⟨(R u109 Z2116 109),(R Z6204 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R Z6857 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z294 u72 72),Z4428,(R Z7842 u64 64),(R Z294 u72 72)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5279 u15 15) u79 79),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2318 109),(R Z6354 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3291 124),Z7082,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z542,Z4692,Z542,Z542⟩,⟨(R u93 Z1592 93),Z5610,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3568,Z7314,Z3568,Z3568⟩⟩,⟨⟨(R Z931 u84 84),Z5010,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1832 44),Z5990,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2747 56),Z6759,(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3852,(R Z7459 u80 80),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4203 u15 15) u79 79),(R (R Z7661 u24 24) u40 40),(R u1 Z103 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5212 u15 15) u79 79),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R Z2184 u108 108),Z6240,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),Z6885,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u8 Z355 8),Z4518,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),(R Z6400 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,Z7165,Z3323,Z3323⟩⟩,⟨⟨(R u44 Z578 44),Z4915,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u92 Z1650 92),Z5661,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2551 113),(R Z6616 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,Z7365,Z3639,Z3639⟩⟩,⟨⟨Z988,Z5045,Z988,Z988⟩,⟨(R Z1868 u108 108),(R Z6026 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2785,(R Z6780 u80 80),Z2785,Z2785⟩,⟨Z3881,(R Z7486 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R (R Z4230 u15 15) u79 79),(R Z7740 u64 64),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u92 Z1335 92),(R (R Z5234 u15 15) u79 79),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2232,Z6286,Z2232,Z2232⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6945 u64 64) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨Z1500,Z5463,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6446 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3420,(R Z7207 u40 40),Z3420,Z3420⟩⟩,⟨⟨Z693,Z4953,Z693,Z693⟩,⟨Z1737,Z5737,Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z6682,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3725,(R Z7405 u80 80),Z3725,Z3725⟩⟩,⟨⟨Z1095,(R (R Z5072 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1954,Z6090,Z1954,Z1954⟩,⟨(R (R Z2838 u103 103) u120 120),Z6804,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z4078,(R (R Z7511 u24 24) u64 64),Z4078,Z4078⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4094,(R Z7531 u40 40),(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),Z5097,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1962,Z6114,Z1962,Z1962⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z6812,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4235 u15 15) u79 79),Z7754,(R Z189 u72 72)⟩,⟨(R u92 Z1346 92),(R (R Z5240 u15 15) u79 79),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2239 u108 108),(R Z6296 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6966,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z481,Z4584,Z481,Z481⟩,⟨(R u29 Z1505 29),Z5476,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6460 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3451,Z7225,Z3451,Z3451⟩⟩,⟨⟨(R Z719 u80 80),Z4959,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1755,Z5754,Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z6694,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3733,(R Z7413 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,Z4134,(R Z7560 u64 64),Z35⟩,⟨Z1146,Z5138,Z1146,Z1146⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6166 u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2965,Z6842,Z2965,Z2965⟩⟩,⟨⟨(R u8 Z261 8),Z4342,(R Z7793 u64 64),(R u8 Z261 8)⟩,⟨(R u92 Z1393 92),(R (R Z5262 u15 15) u79 79),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6334 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z3232 u64 64),Z7064,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z506,Z4654,Z506,Z506⟩,⟨Z1553,Z5566,Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6536,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3525,(R (R Z7299 u40 40) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4989,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1813 u103 103),Z5964,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),Z6735,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3826,(R (R (R Z7433 u24 24) u64 64) u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4183,(R Z7622 u64 64),(R u65 Z69 65)⟩,⟨Z1195,Z5173,Z1195,Z1195⟩,⟨Z2145,Z6218,Z2145,Z2145⟩,⟨Z3018,Z6871,Z3018,Z3018⟩⟩,⟨⟨(R Z299 u72 72),Z4450,(R Z7850 u64 64),(R Z299 u72 72)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R Z5293 u15 15) u79 79),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 Z2323 109),Z6368,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3300,(R Z7099 u40 40),Z3300,Z3300⟩⟩,⟨⟨(R Z559 u79 79),Z4731,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5624,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),Z6582,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,Z7329,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z941 20),Z5020,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1847,(R Z6000 u40 40),Z1847,Z1847⟩,⟨Z2768,Z6766,Z2768,Z2768⟩,⟨Z3861,(R (R Z7465 u40 40) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4211 u15 15) u79 79),(R Z7675 u24 24),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6256,Z2189,Z2189⟩,⟨Z3051,Z6907,Z3051,Z3051⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z4528,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨(R u93 Z1489 93),Z5441,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6414,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R Z7187 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4923 u15 15) u79 79),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5701,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6658,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3671,Z7383,Z3671,Z3671⟩⟩,⟨⟨(R (R (R u20 Z1010 20) u24 24) u28 28),(R (R Z5058 u15 15) u79 79),(R (R (R u20 Z1010 20) u24 24) u28 28),(R (R (R u20 Z1010 20) u24 24) u28 28)⟩,⟨(R u109 Z1906 109),Z6046,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6787 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,⟨Z3886,Z7496,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R Z7540 u40 40),(R u65 Z22 65)⟩,⟨Z1132,Z5114,Z1132,Z1132⟩,⟨Z1968,Z6134,Z1968,Z1968⟩,⟨(R u49 Z2902 49),(R Z6817 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4248 u15 15) u79 79),(R Z7765 u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨Z1353,(R (R Z5246 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u44 Z2244 44),(R (R Z6304 u24 24) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3180 u64 64),Z7007,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z489,Z4596,Z489,Z489⟩,⟨(R u29 Z1509 29),Z5493,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z6472 u24 24),Z2435,Z2435⟩,⟨Z3456,Z7278,Z3456,Z3456⟩⟩,⟨⟨(R u8 Z788 8),Z4965,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1761,Z5778,Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R Z6708 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,(R Z7419 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4147,(R Z7572 u24 24),(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),Z5143,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6178,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2973 124),(R Z6847 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z281,Z4366,(R Z7808 u40 40),Z281⟩,⟨Z1406,(R (R Z5268 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z6344 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3242,(R (R Z7070 u24 24) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z510,Z4668,Z510,Z510⟩,⟨(R u29 Z1564 29),Z5598,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6550,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3534,(R Z7304 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4997,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z5972 u80 80),Z1818,Z1818⟩,⟨Z2731,Z6744,Z2731,Z2731⟩,⟨Z3831,(R Z7448 u80 80),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4188,(R Z7643 u24 24),(R u1 Z90 1)⟩,⟨Z1199,Z5182,Z1199,Z1199⟩,⟨Z2156,Z6226,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z6876,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4466,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1472 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),Z6380,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3309 124),(R Z7114 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4907,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),Z5638,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z6594,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3617,(R Z7341 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z962,Z5027,Z962,Z962⟩,⟨Z1854,Z6012,Z1854,Z1854⟩,⟨Z2778,(R Z6771 u40 40),Z2778,Z2778⟩,⟨Z3874,(R Z7477 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4216 u15 15) u79 79),(R (R Z7684 u24 24) u64 64),(R u65 Z128 65)⟩,⟨Z1307,(R (R Z5224 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u44 Z2197 44),Z6272,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3083 124),(R Z6931 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4534,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z6426,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,(R (R Z7194 u40 40) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4927 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5719,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6668,Z2575,Z2575⟩,⟨Z3677,Z7395,Z3677,Z3677⟩⟩,⟨⟨Z1065,(R (R Z5062 u15 15) u79 79),Z1065,Z1065⟩,⟨(R Z1945 u40 40),(R Z6070 u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u39 Z2807 39),(R (R Z6792 u64 64) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨(R (R Z4054 u15 15) u79 79),(R Z7503 u24 24),(R (R Z4054 u15 15) u79 79),(R (R Z4054 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R Z7544 u40 40),(R u65 Z26 65)⟩,⟨Z1136,Z5121,Z1136,Z1136⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R u113 Z2928 113),(R Z6823 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4314,(R Z7774 u40 40),(R u65 Z227 65)⟩,⟨(R Z1381 u28 28),(R (R Z5251 u15 15) u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 Z2251 44),(R Z6314 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3195,(R Z7026 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z497,Z4604,Z497,Z497⟩,⟨(R u93 Z1529 93),Z5508,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,(R Z6480 u24 24),Z2475,Z2475⟩,⟨Z3496,Z7285,Z3496,Z3496⟩⟩,⟨⟨(R u8 Z792 8),Z4974,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u39 Z1770 39),Z5809,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z6716 u80 80),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,⟨Z3762,(R (R Z7424 u24 24) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,(R (R Z7577 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z1177,Z5152,Z1177,Z1177⟩,⟨(R u45 Z2084 45),Z6194,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2984 124),Z6852,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z291,Z4416,Z7833,Z291⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5275 u15 15) u79 79),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2315 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3260,(R Z7078 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z534 u15 15),Z4676,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6560,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,(R Z7308 u24 24),Z3563,Z3563⟩⟩,⟨⟨Z926,Z5005,Z926,Z926⟩,⟨(R u44 Z1826 44),Z5980,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2742,Z6755,Z2742,Z2742⟩,⟨Z3848,(R (R Z7453 u40 40) u80 80),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4199 u15 15) u79 79),(R Z7654 u24 24),(R u1 Z100 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5209 u15 15) u79 79),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2180,(R Z6235 u80 80),Z2180,Z2180⟩,⟨(R u124 Z3029 124),(R Z6882 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4510,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1476 29),(R (R Z5312 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),Z6392,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,Z7143,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z569 44),Z4911,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u92 Z1643 92),Z5654,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2532 49),(R Z6608 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R Z7361 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R Z984 u84 84),Z5040,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1863,Z6020,Z1863,Z1863⟩,⟨(R Z2782 u120 120),Z6777,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3878,(R (R Z7482 u64 64) u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4226 u15 15) u79 79),Z7735,(R u20 Z157 20)⟩,⟨(R Z1329 u28 28),(R (R Z5229 u15 15) u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2209,Z6280,Z2209,Z2209⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z6941 u80 80),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z455,Z4550,Z455,Z455⟩,⟨(R u93 Z1497 93),Z5458,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6434,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3397,(R Z7200 u80 80),Z3397,Z3397⟩⟩,⟨⟨Z671,(R (R Z4932 u15 15) u79 79),Z671,Z671⟩,⟨Z1733,Z5732,Z1733,Z1733⟩,⟨(R u49 Z2579 49),Z6676,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3684,(R (R Z7399 u24 24) u80 80),Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5067 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z6082,Z1949,Z1949⟩,⟨(R Z2835 u120 120),Z6800,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z4064,(R Z7508 u24 24),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4123 u15 15) u79 79),Z7555,(R u65 Z30 65)⟩,⟨Z1142,Z5127,Z1142,Z1142⟩,⟨(R u39 Z1990 39),Z6154,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2942,(R Z6827 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z244,Z4330,Z7785,Z244⟩,⟨(R u92 Z1389 92),(R (R Z5257 u15 15) u79 79),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6326 u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3207,(R Z7033 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z502,Z4620,Z502,Z502⟩,⟨(R u93 Z1533 93),Z5544,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2485 u80 80),(R Z6488 u24 24),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3505,(R Z7294 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z796,Z4982,Z796,Z796⟩,⟨Z1800,Z5856,Z1800,Z1800⟩,⟨Z2681,Z6727,Z2681,Z2681⟩,⟨Z3767,(R (R Z7429 u24 24) u80 80),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4168,(R Z7606 u40 40),(R u65 Z65 65)⟩,⟨Z1181,Z5160,Z1181,Z1181⟩,⟨(R u109 Z2121 109),Z6210,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,(R Z6858 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R Z295 u72 72),Z4432,Z7844,(R Z295 u72 72)⟩,⟨(R u92 Z1451 92),(R (R Z5280 u15 15) u79 79),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2319 109),(R Z6356 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3293,(R Z7083 u24 24),Z3293,Z3293⟩⟩,⟨⟨Z547,Z4702,Z547,Z547⟩,⟨(R u93 Z1594 93),Z5616,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),(R Z6568 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,Z7318,Z3572,Z3572⟩⟩,⟨⟨(R Z932 u84 84),Z5011,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z1833 44),Z5992,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2748 56),Z6761,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3854,(R (R Z7460 u64 64) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4204 u15 15) u79 79),(R (R Z7662 u24 24) u40 40),(R u1 Z104 1)⟩,⟨Z1254,(R (R Z5213 u15 15) u79 79),Z1254,Z1254⟩,⟨(R Z2185 u108 108),Z6242,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),Z6896,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u8 Z358 8),Z4519,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u93 Z1485 93),Z5433,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),(R Z6402 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3324,(R Z7166 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u44 Z580 44),Z4916,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1656 u80 80),Z5675,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2552 113),(R Z6620 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,Z7367,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z992 20),Z5046,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1869 u108 108),(R Z6028 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2786 u120 120),(R (R Z6781 u24 24) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3882,(R (R Z7488 u64 64) u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4231 u15 15) u79 79),(R Z7742 u40 40),(R u20 Z161 20)⟩,⟨(R u92 Z1336 92),(R (R Z5235 u15 15) u79 79),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2235,Z6288,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6947 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z472,Z4561,Z472,Z472⟩,⟨(R u29 Z1501 29),Z5466,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6448 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3422,Z7212,Z3422,Z3422⟩⟩,⟨⟨Z694,Z4954,Z694,Z694⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨(R u49 Z2591 49),Z6684,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3726,(R Z7407 u80 80),Z3726,Z3726⟩⟩,⟨⟨Z1102,Z5092,Z1102,Z1102⟩,⟨Z1956,Z6094,Z1956,Z1956⟩,⟨(R u56 Z2841 56),(R Z6805 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z4079,(R Z7523 u40 40),Z4079,Z4079⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33460 ok33460)
